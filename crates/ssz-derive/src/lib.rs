extern crate proc_macro;

use proc_macro::TokenStream;
use quote::quote;
use syn::{parse_macro_input, Data, DeriveInput, Fields, Meta};

/// The `#[ssz(...)]` configuration on a type.
#[derive(Default)]
struct SszAttrs {
    transparent: bool,
    progressive_container: bool,
    union_enum: bool,
    /// `active_fields` from `#[ssz(progressive_container, active_fields = [1, 0, 1])]`.
    /// Once `ssz_attrs` returns, it is set for every progressive container, and only for one:
    /// the explicit list, or every field active when the attribute omits it, already checked
    /// against the EIP-7495 rules.
    active_fields: Option<Vec<bool>>,
    /// `#[ssz(enum_behaviour = "compatible_union")]`: an EIP-8016 `CompatibleUnion`, whose
    /// variants name their selectors with `#[ssz(selector = N)]`.
    compatible_union: bool,
    /// The selector of each variant of a union, in declaration order: its position for a
    /// `Union`, its `#[ssz(selector = N)]` for a `CompatibleUnion`. Empty for structs.
    selectors: Vec<u8>,
    /// `#[ssz(hash = "...")]`: the hash function of the type's Merkleization (EIP-8526).
    /// Omitted means SHA-256.
    hash: Option<HashFunction>,
}

/// A hash function that `#[ssz(hash = "...")]` can name (EIP-8526).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HashFunction {
    /// `"sha256"`: 32-byte chunks, the default.
    Sha256,
    /// `"shake256_320"`: 40-byte chunks, `#[derive(HashTreeRoot40)]`.
    Shake256_320,
}

/// Parse every `#[ssz(...)]` attribute on `input`, rejecting unrecognized keys.
///
/// Unknown keys are a hard error rather than being ignored. A typo such as
/// `#[ssz(progresive_container)]` would otherwise silently fall through to plain
/// container merkleization, producing a different root with no diagnostic.
fn ssz_attrs(input: &DeriveInput) -> SszAttrs {
    let mut parsed = SszAttrs::default();

    for attr in &input.attrs {
        if !attr.path().is_ident("ssz") {
            continue;
        }
        if !matches!(&attr.meta, Meta::List(_)) {
            panic!("#[ssz] must be a list, as in #[ssz(transparent)]");
        }
        let result = attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("transparent") {
                reject_duplicate(parsed.transparent, "transparent");
                parsed.transparent = true;
            } else if meta.path.is_ident("progressive_container") {
                reject_duplicate(parsed.progressive_container, "progressive_container");
                parsed.progressive_container = true;
            } else if meta.path.is_ident("active_fields") {
                reject_duplicate(parsed.active_fields.is_some(), "active_fields");
                let array: syn::ExprArray = meta.value()?.parse()?;
                parsed.active_fields = Some(parse_active_fields(&array));
            } else if meta.path.is_ident("enum_behaviour") {
                // Any other value is rejected below, so the two flags record the key.
                reject_duplicate(parsed.union_enum || parsed.compatible_union, "enum_behaviour");
                let value: syn::LitStr = meta.value()?.parse()?;
                match value.value().as_str() {
                    "union" => parsed.union_enum = true,
                    "compatible_union" => parsed.compatible_union = true,
                    other => panic!(
                        "unknown #[ssz(enum_behaviour = \"{other}\")]; expected \"union\" or \
                         \"compatible_union\""
                    ),
                }
            } else if meta.path.is_ident("hash") {
                reject_duplicate(parsed.hash.is_some(), "hash");
                let value: syn::LitStr = meta.value()?.parse()?;
                parsed.hash = Some(match value.value().as_str() {
                    "sha256" => HashFunction::Sha256,
                    "shake256_320" => HashFunction::Shake256_320,
                    other => panic!(
                        "unknown #[ssz(hash = \"{other}\")]; expected \"sha256\" or \"shake256_320\""
                    ),
                });
            } else {
                let key = meta
                    .path
                    .get_ident()
                    .map(ToString::to_string)
                    .unwrap_or_default();
                panic!(
                    "unknown #[ssz({key})]; expected transparent, progressive_container, \
                     active_fields, enum_behaviour or hash"
                );
            }
            Ok(())
        });
        if let Err(e) = result {
            panic!("invalid #[ssz(...)]: {e}");
        }
    }

    reject_field_attrs(input);

    if parsed.transparent && parsed.progressive_container {
        panic!("#[ssz(transparent)] and #[ssz(progressive_container)] are mutually exclusive");
    }
    if parsed.active_fields.is_some() && !parsed.progressive_container {
        panic!("#[ssz(active_fields = [...])] requires #[ssz(progressive_container)]");
    }
    if parsed.union_enum && (parsed.transparent || parsed.progressive_container) {
        panic!("#[ssz(enum_behaviour = \"union\")] does not combine with other #[ssz] keys");
    }
    if parsed.union_enum {
        match &input.data {
            Data::Enum(data) => {
                validate_union(data);
                parsed.selectors = (0..data.variants.len()).map(|i| i as u8).collect();
            }
            _ => panic!("#[ssz(enum_behaviour = \"union\")] applies to enums"),
        }
    }
    if parsed.compatible_union {
        if parsed.transparent || parsed.progressive_container {
            panic!(
                "#[ssz(enum_behaviour = \"compatible_union\")] does not combine with transparent \
                 or progressive_container"
            );
        }
        match &input.data {
            Data::Enum(data) => parsed.selectors = compatible_union_selectors(data),
            _ => panic!("#[ssz(enum_behaviour = \"compatible_union\")] applies to enums"),
        }
    }
    // The spec makes a container with no fields illegal: it would encode to nothing and hash
    // to the zero node, like no value at all. A transparent wrapper has its own rule.
    if let (Data::Struct(data), false) = (&input.data, parsed.transparent) {
        assert!(
            !data.fields.is_empty(),
            "an SSZ container needs at least one field"
        );
    }
    // The EIP-7495 rules are checked here, once, so that every derive enforces them: a
    // progressive container that only derives the codec must be as legal as one that also
    // derives `HashTreeRoot`. Omitted `active_fields` means every field is active, which is
    // legal for 1 to 256 fields.
    if parsed.progressive_container {
        let data = match &input.data {
            Data::Struct(data) => data,
            _ => panic!("#[ssz(progressive_container)] applies to structs, not enums or unions"),
        };
        let num_fields = named_fields(data, "#[ssz(progressive_container)]").len();
        let active_fields = parsed
            .active_fields
            .get_or_insert_with(|| vec![true; num_fields]);
        validate_active_fields(active_fields, num_fields);
    }

    parsed
}

/// Reject `#[ssz(...)]` on a field of a struct or of an enum variant.
///
/// No derive reads an attribute there, so one would be ignored without a word: a key such as
/// `#[ssz(skip)]` would leave the field in the encoding and the root.
fn reject_field_attrs(input: &DeriveInput) {
    let check = |fields: &Fields, owner: &str| {
        for (i, field) in fields.iter().enumerate() {
            if field.attrs.iter().any(|attr| attr.path().is_ident("ssz")) {
                let name = field
                    .ident
                    .as_ref()
                    .map(ToString::to_string)
                    .unwrap_or_else(|| i.to_string());
                panic!(
                    "#[ssz(...)] is not supported on field `{name}` of {owner}; #[ssz] attributes \
                     go on the type, and #[ssz(selector = N)] on compatible union variants"
                );
            }
        }
    };
    match &input.data {
        Data::Struct(data) => check(&data.fields, &format!("`{}`", input.ident)),
        Data::Enum(data) => {
            for variant in &data.variants {
                check(
                    &variant.fields,
                    &format!("variant `{}::{}`", input.ident, variant.ident),
                );
            }
        }
        Data::Union(data) => {
            for field in &data.fields.named {
                if field.attrs.iter().any(|attr| attr.path().is_ident("ssz")) {
                    panic!("#[ssz(...)] is not supported on the fields of a Rust union");
                }
            }
        }
    }
}

/// Reject a key given twice in `#[ssz(...)]`, where the second value would silently replace the
/// first.
fn reject_duplicate(already_given: bool, key: &str) {
    assert!(
        !already_given,
        "duplicate #[ssz({key})]; give each key once"
    );
}

/// The most options a union can have: selectors above 127 are reserved.
///
/// Source: consensus-specs, ssz/simple-serialize.md, "Union".
const MAX_UNION_OPTIONS: usize = 128;

/// Check a union enum against the SSZ rules for `Union[...]`.
///
/// The selector of a variant is its position, so the rules on selectors are rules on the variants.
///
/// Source: consensus-specs, ssz/simple-serialize.md, "Union" and "Illegal types".
///
/// # Panics
///
/// - The enum has no variant, or more than 128.
/// - A variant has an explicit discriminant, which would not be its selector.
/// - A unit variant, the spec's `None`, is not first, or is the only variant.
/// - A variant holds two or more values, named fields, or an empty tuple.
fn validate_union(data: &syn::DataEnum) {
    let count = data.variants.len();
    assert!(count > 0, "a union needs at least one option");
    assert!(
        count <= MAX_UNION_OPTIONS,
        "a union has at most {MAX_UNION_OPTIONS} options, found {count}"
    );
    for (i, variant) in data.variants.iter().enumerate() {
        let name = &variant.ident;
        assert!(
            !variant.attrs.iter().any(|attr| attr.path().is_ident("ssz")),
            "union variant `{name}` has an #[ssz] attribute; only a compatible union \
             (enum_behaviour = \"compatible_union\") gives its variants a selector"
        );
        // An explicit discriminant would read as the selector, but the selector is the position.
        assert!(
            variant.discriminant.is_none(),
            "union variant `{name}` has an explicit discriminant; its selector is its position"
        );
        match &variant.fields {
            Fields::Unnamed(f) if f.unnamed.len() == 1 => {}
            Fields::Unit if i == 0 => {
                assert!(
                    count > 1,
                    "a union cannot have `None` (`{name}`) as its only option"
                );
            }
            Fields::Unit => {
                panic!("union variant `{name}` holds no value; only the first option may be `None`")
            }
            _ => panic!("union variant `{name}` must hold one unnamed value, as in `{name}(T)`"),
        }
    }
}

/// The selectors of an EIP-8016 compatible union, from the `#[ssz(selector = N)]` of each
/// variant, in declaration order.
///
/// Source: EIP-8016, "CompatibleUnion".
///
/// # Panics
///
/// - The enum has no variant.
/// - A variant has an explicit discriminant, has no `#[ssz(selector = N)]` or more than one, or
///   holds anything but one unnamed value: a compatible union has no `None` option.
/// - A selector is outside `1..=127`, or two variants have the same selector.
fn compatible_union_selectors(data: &syn::DataEnum) -> Vec<u8> {
    assert!(
        !data.variants.is_empty(),
        "a compatible union needs at least one option"
    );
    let mut selectors: Vec<u8> = Vec::new();
    for variant in &data.variants {
        let name = &variant.ident;
        assert!(
            variant.discriminant.is_none(),
            "compatible union variant `{name}` has an explicit discriminant; give its selector \
             with #[ssz(selector = N)]"
        );
        match &variant.fields {
            Fields::Unnamed(f) if f.unnamed.len() == 1 => {}
            _ => panic!(
                "compatible union variant `{name}` must hold one unnamed value, as in `{name}(T)`"
            ),
        }
        let mut selector: Option<u8> = None;
        for attr in &variant.attrs {
            if !attr.path().is_ident("ssz") {
                continue;
            }
            let result = attr.parse_nested_meta(|meta| {
                if meta.path.is_ident("selector") {
                    reject_duplicate(selector.is_some(), "selector");
                    let value: syn::LitInt = meta.value()?.parse()?;
                    let parsed: u64 = value.base10_parse()?;
                    assert!(
                        (1..=127).contains(&parsed),
                        "compatible union selector {parsed} of `{name}` is outside 1..=127"
                    );
                    selector = Some(parsed as u8);
                    Ok(())
                } else {
                    let key = meta
                        .path
                        .get_ident()
                        .map(ToString::to_string)
                        .unwrap_or_default();
                    panic!("unknown #[ssz({key})] on variant `{name}`; expected selector")
                }
            });
            if let Err(e) = result {
                panic!("invalid #[ssz(...)] on variant `{name}`: {e}");
            }
        }
        let selector = selector.unwrap_or_else(|| {
            panic!("compatible union variant `{name}` needs #[ssz(selector = N)], N in 1..=127")
        });
        assert!(
            !selectors.contains(&selector),
            "compatible union selector {selector} is given twice"
        );
        selectors.push(selector);
    }
    selectors
}

/// Parse an `active_fields` array literal such as `[1, 0, 1]` into booleans.
fn parse_active_fields(array: &syn::ExprArray) -> Vec<bool> {
    array
        .elems
        .iter()
        .map(|elem| match elem {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Int(int),
                ..
            }) => match int.base10_digits() {
                "0" => false,
                "1" => true,
                other => panic!("active_fields entries must be 0 or 1, found {other}"),
            },
            _ => panic!("active_fields entries must be the integer literals 0 or 1"),
        })
        .collect()
}

/// The named fields of a struct, or a compile error naming `context`.
fn named_fields<'a>(
    data: &'a syn::DataStruct,
    context: &str,
) -> &'a syn::punctuated::Punctuated<syn::Field, syn::token::Comma> {
    match &data.fields {
        Fields::Named(f) => &f.named,
        _ => panic!("{context} can only be derived for structs with named fields"),
    }
}

/// A `hash_tree_root` call per named field, in declaration order.
fn field_root_exprs(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
) -> Vec<proc_macro2::TokenStream> {
    fields
        .iter()
        .map(|f| {
            let field_name = f.ident.as_ref().unwrap();
            quote! {
                libssz_merkle::HashTreeRoot::hash_tree_root(&self.#field_name, hasher)
            }
        })
        .collect()
}

/// Get the single inner type from a transparent struct.
fn transparent_field_info(data: &syn::DataStruct) -> (proc_macro2::TokenStream, syn::Type) {
    match &data.fields {
        Fields::Unnamed(f) if f.unnamed.len() == 1 => {
            let ty = f.unnamed.first().unwrap().ty.clone();
            let idx = syn::Index::from(0);
            (quote! { self.#idx }, ty)
        }
        Fields::Named(f) if f.named.len() == 1 => {
            let field = f.named.first().unwrap();
            let field_name = field.ident.as_ref().unwrap();
            let ty = field.ty.clone();
            (quote! { self.#field_name }, ty)
        }
        _ => panic!("#[ssz(transparent)] requires exactly one field"),
    }
}

// ── SszEncode ──

#[proc_macro_derive(SszEncode, attributes(ssz))]
pub fn derive_ssz_encode(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = &input.ident;
    let attrs = ssz_attrs(&input);
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();

    let expanded = match &input.data {
        Data::Struct(data_struct) => {
            if attrs.transparent {
                derive_encode_transparent(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_struct,
                )
            } else {
                derive_encode_struct(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_struct,
                )
            }
        }
        Data::Enum(data_enum) => {
            if attrs.union_enum || attrs.compatible_union {
                derive_encode_union_enum(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_enum,
                    &attrs.selectors,
                )
            } else {
                panic!(
                    "SszEncode for enums requires #[ssz(enum_behaviour = \"union\")] or \
                     #[ssz(enum_behaviour = \"compatible_union\")]"
                )
            }
        }
        Data::Union(_) => panic!("SszEncode cannot be derived for Rust unions"),
    };

    expanded.into()
}

fn derive_encode_transparent(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataStruct,
) -> proc_macro2::TokenStream {
    let (field_access, inner_ty) = transparent_field_info(data);

    quote! {
        impl #impl_generics libssz::SszEncode for #name #ty_generics #where_clause {
            fn is_fixed_size() -> bool {
                <#inner_ty as libssz::SszEncode>::is_fixed_size()
            }

            fn fixed_size() -> usize {
                <#inner_ty as libssz::SszEncode>::fixed_size()
            }

            fn encoded_len(&self) -> usize {
                libssz::SszEncode::encoded_len(&#field_access)
            }

            fn ssz_append(&self, buf: &mut Vec<u8>) {
                libssz::SszEncode::ssz_append(&#field_access, buf);
            }

            fn ssz_has_write_fixed() -> bool {
                <#inner_ty as libssz::SszEncode>::ssz_has_write_fixed()
            }

            fn ssz_write_fixed(&self, out: &mut [u8]) {
                libssz::SszEncode::ssz_write_fixed(&#field_access, out);
            }
        }
    }
}

fn derive_encode_struct(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataStruct,
) -> proc_macro2::TokenStream {
    let fields = match &data.fields {
        Fields::Named(f) => &f.named,
        _ => panic!("SszEncode can only be derived for structs with named fields"),
    };

    let field_names: Vec<_> = fields.iter().map(|f| f.ident.as_ref().unwrap()).collect();
    let field_types: Vec<_> = fields.iter().map(|f| &f.ty).collect();

    // is_fixed_size: all fields must be fixed
    let is_fixed_checks = field_types.iter().map(|ty| {
        quote! { <#ty as libssz::SszEncode>::is_fixed_size() }
    });

    // fixed_size: sum of fixed sizes (only valid if is_fixed_size)
    let fixed_size_terms: Vec<_> = field_types
        .iter()
        .map(|ty| {
            quote! { <#ty as libssz::SszEncode>::fixed_size() }
        })
        .collect();

    // encoded_len — wrap in braces so `+` separator works between if-exprs
    let encoded_len_terms: Vec<_> = field_names
        .iter()
        .zip(field_types.iter())
        .map(|(fname, ty)| {
            quote! {
                {
                    if <#ty as libssz::SszEncode>::is_fixed_size() {
                        <#ty as libssz::SszEncode>::fixed_size()
                    } else {
                        4 + libssz::SszEncode::encoded_len(&self.#fname)
                    }
                }
            }
        })
        .collect();

    // ssz_append: use ContainerEncoder
    let append_stmts: Vec<_> = field_names
        .iter()
        .zip(field_types.iter())
        .map(|(fname, ty)| {
            quote! {
                if <#ty as libssz::SszEncode>::is_fixed_size() {
                    encoder.append_fixed(&self.#fname);
                } else {
                    encoder.append_variable(&self.#fname);
                };
            }
        })
        .collect();

    // Fast path for all-fixed containers: direct appends, no ContainerEncoder
    let direct_append_stmts: Vec<_> = field_names
        .iter()
        .zip(field_types.iter())
        .map(|(fname, ty)| {
            quote! {
                <#ty as libssz::SszEncode>::ssz_append(&self.#fname, buf);
            }
        })
        .collect();

    // Compute fixed_part_len for ContainerEncoder — same pattern as decode
    let encode_fixed_part_len_terms: Vec<_> = field_types
        .iter()
        .map(|ty| {
            quote! {
                {
                    if <#ty as libssz::SszEncode>::is_fixed_size() {
                        <#ty as libssz::SszEncode>::fixed_size()
                    } else {
                        4usize
                    }
                }
            }
        })
        .collect();

    // ssz_has_write_fixed: every field must be able to write itself into a `&mut [u8]`.
    let has_write_fixed_checks = field_types.iter().map(|ty| {
        quote! { <#ty as libssz::SszEncode>::ssz_has_write_fixed() }
    });

    // ssz_write_fixed: each field into its own segment of `out`. `split_at_mut` splits off
    // the segment of every field but the last, which keeps the rest (and the
    // `copy_from_slice` at the bottom requires the length to be exact).
    let field_count = field_names.len();
    let write_fixed_stmts: Vec<_> = field_names
        .iter()
        .zip(field_types.iter())
        .enumerate()
        .map(|(i, (fname, ty))| {
            if i + 1 == field_count {
                quote! {
                    <#ty as libssz::SszEncode>::ssz_write_fixed(&self.#fname, __rest);
                }
            } else {
                quote! {
                    let (__head, __rest) =
                        __rest.split_at_mut(<#ty as libssz::SszEncode>::fixed_size());
                    <#ty as libssz::SszEncode>::ssz_write_fixed(&self.#fname, __head);
                }
            }
        })
        .collect();
    let write_fixed_body = if field_count == 0 {
        quote! {
            let _ = out;
        }
    } else {
        quote! {
            let __rest = out;
            #(#write_fixed_stmts)*
        }
    };

    quote! {
        impl #impl_generics libssz::SszEncode for #name #ty_generics #where_clause {
            fn is_fixed_size() -> bool {
                true #(&& #is_fixed_checks)*
            }

            fn fixed_size() -> usize {
                if <Self as libssz::SszEncode>::is_fixed_size() {
                    0 #(+ #fixed_size_terms)*
                } else {
                    0
                }
            }

            fn encoded_len(&self) -> usize {
                0 #(+ #encoded_len_terms)*
            }

            fn ssz_append(&self, buf: &mut Vec<u8>) {
                if <Self as libssz::SszEncode>::ssz_has_write_fixed() {
                    // Fixed size and every field with a direct write: grow the buffer
                    // once and write each field in place.
                    //
                    // The fill is fully overwritten, so its value does not matter. It is
                    // not zero on purpose: on a freshly allocated buffer the compiler fuses
                    // `malloc` + zero fill into a `calloc`, which in glibc costs more than
                    // twice as much as `malloc` for these sizes.
                    let __start = buf.len();
                    let __end = __start + <Self as libssz::SszEncode>::fixed_size();
                    buf.resize(__end, 0xff);
                    libssz::SszEncode::ssz_write_fixed(self, &mut buf[__start..__end]);
                } else if <Self as libssz::SszEncode>::is_fixed_size() {
                    #(#direct_append_stmts)*
                } else {
                    let fixed_part_len: usize = 0 #(+ #encode_fixed_part_len_terms)*;
                    let total_len = libssz::SszEncode::encoded_len(self);
                    let mut encoder = libssz::ContainerEncoder::with_capacity(buf, fixed_part_len, total_len);
                    #(#append_stmts)*
                    encoder.finalize();
                }
            }

            fn ssz_append_fixed_slice(items: &[Self], buf: &mut Vec<u8>)
            where
                Self: Sized,
            {
                // Indexed `while` instead of `for item in items` (no iterators).
                let __size = <Self as libssz::SszEncode>::fixed_size();
                buf.reserve(__size * items.len());
                if <Self as libssz::SszEncode>::ssz_has_write_fixed() {
                    // Direct write, in batches: one `resize` for the items that fit in
                    // 1 KB, and each one written in place. Measured against one `resize`
                    // per item: half the time on lists that fit in the cache, and a bit
                    // less on 121 MB lists. With a single `resize`, or with batches of
                    // 4 KB or more, lists that do not fit in the cache came out slower
                    // than with one `resize` per item; most likely because of the fill's
                    // `memset`, which in glibc switches strategy from 2 KB on.
                    let __per = if __size == 0 || __size >= 1024 { 1 } else { 1024 / __size };
                    let mut __i = 0;
                    while __i < items.len() {
                        let __m = if items.len() - __i < __per { items.len() - __i } else { __per };
                        let __start = buf.len();
                        buf.resize(__start + __size * __m, 0xff);
                        let mut __j = 0;
                        while __j < __m {
                            let __at = __start + __j * __size;
                            libssz::SszEncode::ssz_write_fixed(&items[__i + __j], &mut buf[__at..__at + __size]);
                            __j += 1;
                        }
                        __i += __m;
                    }
                } else {
                    // Each item goes through `ssz_append`.
                    let mut __i = 0;
                    while __i < items.len() {
                        items[__i].ssz_append(buf);
                        __i += 1;
                    }
                }
            }

            fn ssz_has_write_fixed() -> bool {
                true #(&& #has_write_fixed_checks)*
            }

            fn ssz_write_fixed(&self, out: &mut [u8]) {
                if <Self as libssz::SszEncode>::ssz_has_write_fixed() {
                    #write_fixed_body
                } else {
                    // The trait default: through a temporary buffer.
                    let mut __tmp = Vec::with_capacity(out.len());
                    libssz::SszEncode::ssz_append(self, &mut __tmp);
                    out.copy_from_slice(&__tmp);
                }
            }
        }
    }
}

fn derive_encode_union_enum(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataEnum,
    selectors: &[u8],
) -> proc_macro2::TokenStream {
    let variant_arms: Vec<_> = data
        .variants
        .iter()
        .enumerate()
        .map(|(i, variant)| {
            let variant_name = &variant.ident;
            let selector = selectors[i];
            match &variant.fields {
                Fields::Unnamed(f) if f.unnamed.len() == 1 => {
                    quote! {
                        #name::#variant_name(inner) => {
                            buf.push(#selector);
                            libssz::SszEncode::ssz_append(inner, buf);
                        }
                    }
                }
                Fields::Unit => {
                    quote! {
                        #name::#variant_name => {
                            buf.push(#selector);
                        }
                    }
                }
                _ => panic!("Union enum variants must have exactly 0 or 1 fields"),
            }
        })
        .collect();

    let encoded_len_arms: Vec<_> = data
        .variants
        .iter()
        .map(|variant| {
            let variant_name = &variant.ident;
            match &variant.fields {
                Fields::Unnamed(_) => {
                    quote! {
                        #name::#variant_name(inner) => 1 + libssz::SszEncode::encoded_len(inner)
                    }
                }
                Fields::Unit => {
                    quote! {
                        #name::#variant_name => 1
                    }
                }
                _ => panic!("Union enum variants must have exactly 0 or 1 fields"),
            }
        })
        .collect();

    quote! {
        impl #impl_generics libssz::SszEncode for #name #ty_generics #where_clause {
            fn is_fixed_size() -> bool { false }
            fn fixed_size() -> usize { 0 }

            fn encoded_len(&self) -> usize {
                match self {
                    #(#encoded_len_arms,)*
                }
            }

            fn ssz_append(&self, buf: &mut Vec<u8>) {
                match self {
                    #(#variant_arms)*
                }
            }
        }
    }
}

// ── SszDecode ──

#[proc_macro_derive(SszDecode, attributes(ssz))]
pub fn derive_ssz_decode(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = &input.ident;
    let attrs = ssz_attrs(&input);
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();

    let expanded = match &input.data {
        Data::Struct(data_struct) => {
            if attrs.transparent {
                derive_decode_transparent(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_struct,
                )
            } else {
                derive_decode_struct(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_struct,
                )
            }
        }
        Data::Enum(data_enum) => {
            if attrs.union_enum || attrs.compatible_union {
                derive_decode_union_enum(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_enum,
                    &attrs.selectors,
                )
            } else {
                panic!(
                    "SszDecode for enums requires #[ssz(enum_behaviour = \"union\")] or \
                     #[ssz(enum_behaviour = \"compatible_union\")]"
                )
            }
        }
        Data::Union(_) => panic!("SszDecode cannot be derived for Rust unions"),
    };

    expanded.into()
}

fn derive_decode_transparent(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataStruct,
) -> proc_macro2::TokenStream {
    let (_, inner_ty) = transparent_field_info(data);

    let constructor = match &data.fields {
        Fields::Unnamed(_) => quote! { #name(inner) },
        Fields::Named(f) => {
            let field_name = f.named.first().unwrap().ident.as_ref().unwrap();
            quote! { #name { #field_name: inner } }
        }
        _ => panic!("#[ssz(transparent)] requires exactly one field"),
    };

    quote! {
        impl #impl_generics libssz::SszDecode for #name #ty_generics #where_clause {
            fn is_fixed_size() -> bool {
                <#inner_ty as libssz::SszDecode>::is_fixed_size()
            }

            fn fixed_size() -> usize {
                <#inner_ty as libssz::SszDecode>::fixed_size()
            }

            fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, libssz::DecodeError> {
                let inner = <#inner_ty as libssz::SszDecode>::from_ssz_bytes(bytes)?;
                Ok(#constructor)
            }
        }
    }
}

fn derive_decode_struct(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataStruct,
) -> proc_macro2::TokenStream {
    let fields = match &data.fields {
        Fields::Named(f) => &f.named,
        _ => panic!("SszDecode can only be derived for structs with named fields"),
    };

    let field_names: Vec<_> = fields.iter().map(|f| f.ident.as_ref().unwrap()).collect();
    let field_types: Vec<_> = fields.iter().map(|f| &f.ty).collect();

    // is_fixed_size
    let is_fixed_checks = field_types.iter().map(|ty| {
        quote! { <#ty as libssz::SszDecode>::is_fixed_size() }
    });

    // fixed_size
    let fixed_size_terms: Vec<_> = field_types
        .iter()
        .map(|ty| {
            quote! { <#ty as libssz::SszDecode>::fixed_size() }
        })
        .collect();

    // Compute fixed_part_len at runtime — wrap in braces for `+` separator
    let fixed_part_len_terms: Vec<_> = field_types
        .iter()
        .map(|ty| {
            quote! {
                {
                    if <#ty as libssz::SszDecode>::is_fixed_size() {
                        <#ty as libssz::SszDecode>::fixed_size()
                    } else {
                        4usize
                    }
                }
            }
        })
        .collect();

    // Fixed-part pass: decode_fixed for fixed fields, read_variable_offset for variable
    let fixed_pass_stmts = field_names
        .iter()
        .zip(field_types.iter())
        .map(|(fname, ty)| {
            // A single call to `decode_fixed_part` with `?`: the same `if`, but inside
            // the method. With the `if` and its `?`s inlined, Aeneas duplicates what follows
            // in each branch and the translated code grows as 2^fields.
            quote! {
                let #fname = decoder.decode_fixed_part::<#ty>()?;
            }
        });

    // Variable-part pass: decode_variable for variable fields
    let variable_pass_stmts = field_names
        .iter()
        .zip(field_types.iter())
        .map(|(fname, ty)| {
            // Same here: `decode_variable_part` does the `if` inside.
            quote! {
                let #fname = decoder.decode_variable_part::<#ty>(#fname)?;
            }
        });

    // Inline field-by-field decode for all-fixed containers, used by both
    // from_ssz_bytes and ssz_decode_fixed_vec.
    let fixed_decode_stmts: Vec<_> = field_names
        .iter()
        .zip(field_types.iter())
        .map(|(fname, ty)| {
            quote! {
                let (#fname, __remaining) = {
                    let (slice, rest) = __remaining.split_at(<#ty as libssz::SszDecode>::fixed_size());
                    (<#ty as libssz::SszDecode>::from_ssz_bytes(slice)?, rest)
                };
            }
        })
        .collect();

    quote! {
        impl #impl_generics libssz::SszDecode for #name #ty_generics #where_clause {
            fn is_fixed_size() -> bool {
                true #(&& #is_fixed_checks)*
            }

            fn fixed_size() -> usize {
                if <Self as libssz::SszDecode>::is_fixed_size() {
                    0 #(+ #fixed_size_terms)*
                } else {
                    0
                }
            }

            fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, libssz::DecodeError> {
                if <Self as libssz::SszDecode>::is_fixed_size() {
                    let expected = <Self as libssz::SszDecode>::fixed_size();
                    if bytes.len() != expected {
                        return Err(libssz::DecodeError::InvalidFixedLength { expected, got: bytes.len() });
                    }
                    let __remaining = bytes;
                    #(#fixed_decode_stmts)*
                    Ok(#name {
                        #(#field_names,)*
                    })
                } else {
                    let fixed_part_len: usize = 0 #(+ #fixed_part_len_terms)*;
                    let mut decoder = libssz::ContainerDecoder::new(bytes, fixed_part_len)?;

                    // Fixed-part pass
                    #(#fixed_pass_stmts)*

                    // Variable-part pass
                    #(#variable_pass_stmts)*

                    Ok(#name {
                        #(#field_names,)*
                    })
                }
            }

            fn ssz_decode_fixed_vec(bytes: &[u8]) -> Result<Vec<Self>, libssz::DecodeError> {
                if <Self as libssz::SszDecode>::is_fixed_size() {
                    let item_size = <Self as libssz::SszDecode>::fixed_size();
                    if item_size > 0 && bytes.len() % item_size != 0 {
                        return Err(libssz::DecodeError::InvalidByteLength {
                            expected: item_size,
                            got: bytes.len(),
                        });
                    }
                    let count = if item_size > 0 { bytes.len() / item_size } else { 0 };
                    let mut result = Vec::with_capacity(count);
                    // Inline per-item decode: skip struct-level length check
                    // since chunks_exact guarantees correct chunk size.
                    // Indexed `while` instead of `chunks_exact` (no iterators). The
                    // `assert!` is the panic of `chunks_exact(0)`.
                    assert!(item_size != 0, "chunk size must be non-zero");
                    let mut __i = 0;
                    while __i < count {
                        let __remaining = &bytes[__i * item_size..(__i + 1) * item_size];
                        #(#fixed_decode_stmts)*
                        result.push(#name {
                            #(#field_names,)*
                        });
                        __i += 1;
                    }
                    Ok(result)
                } else {
                    // Variable-size: fall back to default
                    // (`while` instead of `chunks_exact().map().collect()`; it stops at the
                    // first error, like `collect` into a `Result`).
                    let item_size = <Self as libssz::SszDecode>::fixed_size();
                    assert!(item_size != 0, "chunk size must be non-zero");
                    let count = bytes.len() / item_size;
                    let mut result = Vec::with_capacity(count);
                    let mut __i = 0;
                    while __i < count {
                        result.push(<Self as libssz::SszDecode>::from_ssz_bytes(
                            &bytes[__i * item_size..(__i + 1) * item_size],
                        )?);
                        __i += 1;
                    }
                    Ok(result)
                }
            }
        }
    }
}

fn derive_decode_union_enum(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataEnum,
    selectors: &[u8],
) -> proc_macro2::TokenStream {
    let variant_arms: Vec<_> = data
        .variants
        .iter()
        .enumerate()
        .map(|(i, variant)| {
            let variant_name = &variant.ident;
            let selector = selectors[i];
            match &variant.fields {
                Fields::Unnamed(f) if f.unnamed.len() == 1 => {
                    let ty = &f.unnamed.first().unwrap().ty;
                    quote! {
                        #selector => {
                            let inner = <#ty as libssz::SszDecode>::from_ssz_bytes(&bytes[1..])?;
                            Ok(#name::#variant_name(inner))
                        }
                    }
                }
                Fields::Unit => {
                    quote! {
                        #selector => {
                            if bytes.len() != 1 {
                                return Err(libssz::DecodeError::AdditionalBytes {
                                    expected: 1,
                                    got: bytes.len(),
                                });
                            }
                            Ok(#name::#variant_name)
                        }
                    }
                }
                _ => panic!("Union enum variants must have exactly 0 or 1 fields"),
            }
        })
        .collect();

    quote! {
        impl #impl_generics libssz::SszDecode for #name #ty_generics #where_clause {
            fn is_fixed_size() -> bool { false }
            fn fixed_size() -> usize { 0 }

            fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, libssz::DecodeError> {
                if bytes.is_empty() {
                    return Err(libssz::DecodeError::EmptyInput);
                }
                let selector = bytes[0];
                match selector {
                    #(#variant_arms)*
                    s => Err(libssz::DecodeError::InvalidUnionSelector(s)),
                }
            }
        }
    }
}

// ── HashTreeRoot ──

/// Derive [`libssz_merkle::HashTreeRoot`](https://docs.rs/libssz-merkle/latest/libssz_merkle/trait.HashTreeRoot.html).
///
/// A plain struct merkleizes as an SSZ container: the field roots become the
/// leaves of a binary tree. The `#[ssz(...)]` attribute selects other shapes:
///
/// - `#[ssz(transparent)]` on a single-field struct roots to the inner value's
///   own root, adding no tree level of its own.
/// - `#[ssz(enum_behaviour = "union")]` is required on enums, and mixes the
///   selector into the root.
///   The selector of a variant is its position, so variants take no explicit discriminants.
///   A union has 1 to 128 variants, since selectors above 127 are reserved.
///   Each variant holds one unnamed value.
///   Only the first variant may be a unit variant, the spec's `None`, and only if another follows.
/// - `#[ssz(progressive_container)]` merkleizes as an EIP-7495
///   `ProgressiveContainer`.
///
/// An unrecognized key is a compile error, so a misspelled attribute cannot
/// silently select a different merkleization scheme.
///
/// `#[ssz(enum_behaviour = "compatible_union")]` is refused too: an EIP-8016
/// `CompatibleUnion` is a SHAKE256/320 type, derived with `HashTreeRoot40` and
/// `#[ssz(hash = "shake256_320")]`, which checks the compatibility of its options.
///
/// # Progressive containers
///
/// The root is
/// `mix_in_active_fields(merkleize_progressive(chunks), active_fields)`, where
/// each active position contributes the next field root in declaration order
/// and each inactive position contributes a zero chunk.
///
/// `active_fields` defaults to every field active. Pass it explicitly for a
/// container with inactive (deprecated) fields:
///
/// ```
/// use libssz_derive::HashTreeRoot;
///
/// #[derive(HashTreeRoot)]
/// #[ssz(progressive_container, active_fields = [1, 0, 1, 0, 1])]
/// struct Foo {
///     a: u8,        // active_fields[0]
///     b: u64,       // active_fields[2]
///     c: [u8; 32],  // active_fields[4]
/// }
/// ```
///
/// The EIP-7495 legality rules are enforced at compile time, by every derive
/// (`SszEncode`, `SszDecode` and `HashTreeRoot`): `active_fields` must be
/// non-empty, hold at most 256 entries, not end in `0`, and have exactly as
/// many `1` entries as the struct has fields. Without `active_fields`, the
/// struct must have 1 to 256 fields.
#[proc_macro_derive(HashTreeRoot, attributes(ssz))]
pub fn derive_hash_tree_root(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = &input.ident;
    let attrs = ssz_attrs(&input);
    // EIP-8526: a type has one hash function, and a SHAKE256/320 one has 40-byte roots.
    assert!(
        attrs.hash != Some(HashFunction::Shake256_320),
        "a #[ssz(hash = \"shake256_320\")] type derives HashTreeRoot40, not HashTreeRoot"
    );
    // EIP-8016 compatible unions come with SHAKE256/320 only, where `HashTreeRoot40` checks that
    // their options are compatible; a SHA-256 root would skip that check.
    assert!(
        !attrs.compatible_union,
        "#[ssz(enum_behaviour = \"compatible_union\")] is not supported by \
         #[derive(HashTreeRoot)]: a compatible union derives HashTreeRoot40 with \
         #[ssz(hash = \"shake256_320\")]"
    );
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();

    let expanded = match &input.data {
        Data::Struct(data_struct) => {
            if attrs.transparent {
                derive_htr_transparent(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_struct,
                )
            } else if let Some(active_fields) = attrs.active_fields.as_deref() {
                // `ssz_attrs` sets `active_fields` for every progressive container, and only
                // for one.
                derive_htr_progressive_container(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_struct,
                    active_fields,
                )
            } else {
                derive_htr_struct(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_struct,
                )
            }
        }
        Data::Enum(data_enum) => {
            if attrs.union_enum {
                derive_htr_union_enum(
                    name,
                    &impl_generics,
                    &ty_generics,
                    where_clause,
                    data_enum,
                    &attrs.selectors,
                )
            } else {
                panic!("HashTreeRoot for enums requires #[ssz(enum_behaviour = \"union\")]")
            }
        }
        Data::Union(_) => panic!("HashTreeRoot cannot be derived for Rust unions"),
    };

    expanded.into()
}

fn derive_htr_transparent(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataStruct,
) -> proc_macro2::TokenStream {
    let (field_access, field_ty) = transparent_field_info(data);

    // A transparent struct is its field, so it is basic exactly when the
    // field is: a collection of `Gwei(u64)` packs like one of `u64`.
    quote! {
        impl #impl_generics libssz_merkle::HashTreeRoot for #name #ty_generics #where_clause {
            fn hash_tree_root(&self, hasher: &impl libssz_merkle::Sha256Hasher) -> libssz_merkle::Node {
                libssz_merkle::HashTreeRoot::hash_tree_root(&#field_access, hasher)
            }

            fn is_basic_type() -> bool {
                <#field_ty as libssz_merkle::HashTreeRoot>::is_basic_type()
            }
        }
    }
}

fn derive_htr_struct(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataStruct,
) -> proc_macro2::TokenStream {
    let fields = named_fields(data, "HashTreeRoot");
    let field_roots = field_root_exprs(fields);
    let num_fields = fields.len();
    let row = htr_row_struct(fields);

    quote! {
        impl #impl_generics libssz_merkle::HashTreeRoot for #name #ty_generics #where_clause {
            fn hash_tree_root(&self, hasher: &impl libssz_merkle::Sha256Hasher) -> libssz_merkle::Node {
                let mut field_roots: [libssz_merkle::Node; #num_fields] = [
                    #(#field_roots,)*
                ];
                libssz_merkle::merkleize_in_place(hasher, &mut field_roots, None)
            }

            #row
        }
    }
}

/// `hash_tree_root_width` and `hash_tree_root_row` of a container, so that
/// [`libssz_merkle::hash_tree_roots`] hashes the trees of many items together. A
/// container's tree is the tree of its field roots, padded with zero chunks to a power of
/// two: the width. The row is those field roots and those zero chunks.
///
/// Padding with zero chunks and hashing them is the definition of the root; the
/// one-by-one `hash_tree_root` reaches the same result without hashing pairs of zero
/// subtrees.
///
/// Containers of more than 32 fields keep the defaults: a row of one node, the root.
fn htr_row_struct(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
) -> proc_macro2::TokenStream {
    let num_fields = fields.len();
    let width = num_fields.next_power_of_two();
    if num_fields == 0 || width > 32 {
        return quote! {};
    }
    let roots = field_root_exprs(fields);
    let writes = roots
        .iter()
        .enumerate()
        .map(|(i, root)| quote! { row[#i] = #root; });
    let zeros = (num_fields..width).map(|i| quote! { row[#i] = [0u8; 32]; });
    quote! {
        fn hash_tree_root_width() -> usize {
            #width
        }

        fn hash_tree_root_row(
            &self,
            hasher: &impl libssz_merkle::Sha256Hasher,
            row: &mut [libssz_merkle::Node],
        ) {
            #(#writes)*
            #(#zeros)*
        }
    }
}

/// Validate an `active_fields` configuration against the EIP-7495 legality
/// rules in consensus-specs `ssz/simple-serialize.md`.
///
/// The 256-entry cap is the spec's own: `mix_in_active_fields` hashes
/// `pack_bits(active_fields)` as a single chunk, which holds only up to 256 bits.
fn validate_active_fields(active_fields: &[bool], num_fields: usize) {
    assert!(
        !active_fields.is_empty(),
        "#[ssz(progressive_container)] requires at least one field"
    );
    assert!(
        active_fields.len() <= 256,
        "#[ssz(progressive_container)] allows at most 256 active_fields entries, found {}",
        active_fields.len()
    );
    assert!(
        *active_fields.last().unwrap(),
        "#[ssz(progressive_container)] active_fields must not end in 0"
    );
    let active_count = active_fields.iter().filter(|&&active| active).count();
    assert_eq!(
        active_count, num_fields,
        "#[ssz(progressive_container)] active_fields has {active_count} active entries \
         but the struct has {num_fields} fields"
    );
}

/// The single chunk that `pack_bits(active_fields)` produces.
///
/// `active_fields` holds at most 256 bits, so it always packs into exactly one
/// 32-byte chunk. Mirrors `libssz_merkle::mix_in_active_fields`.
fn active_fields_node(active_fields: &[bool]) -> [u8; 32] {
    let mut node = [0u8; 32];
    for (i, &active) in active_fields.iter().enumerate() {
        if active {
            node[i / 8] |= 1 << (i % 8);
        }
    }
    node
}

/// `HashTreeRoot` for an EIP-7495 `ProgressiveContainer`, given the `active_fields`
/// that `ssz_attrs` resolved and validated.
///
/// The `active_fields` chunk is folded in here rather than rebuilt on every
/// call: it is fully determined by the configuration, so calling
/// `mix_in_active_fields` would repack it, and allocate twice, per root.
fn derive_htr_progressive_container(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataStruct,
    active_fields: &[bool],
) -> proc_macro2::TokenStream {
    let fields = named_fields(data, "#[ssz(progressive_container)]");

    let mut field_roots = field_root_exprs(fields).into_iter();
    let chunks: Vec<proc_macro2::TokenStream> = active_fields
        .iter()
        .map(|&active| {
            if active {
                field_roots
                    .next()
                    .expect("active count matches field count")
            } else {
                quote! { [0u8; 32] }
            }
        })
        .collect();
    let num_chunks = chunks.len();
    let active_node = active_fields_node(active_fields);
    let active_node_bytes = active_node.iter();

    quote! {
        impl #impl_generics libssz_merkle::HashTreeRoot for #name #ty_generics #where_clause {
            fn hash_tree_root(&self, hasher: &impl libssz_merkle::Sha256Hasher) -> libssz_merkle::Node {
                const ACTIVE_FIELDS: libssz_merkle::Node = [#(#active_node_bytes),*];
                let chunks: [libssz_merkle::Node; #num_chunks] = [
                    #(#chunks,)*
                ];
                let root = libssz_merkle::merkleize_progressive(hasher, &chunks);
                libssz_merkle::hash_nodes(hasher, &root, &ACTIVE_FIELDS)
            }
        }
    }
}

fn derive_htr_union_enum(
    name: &syn::Ident,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
    data: &syn::DataEnum,
    selectors: &[u8],
) -> proc_macro2::TokenStream {
    let variant_arms: Vec<_> = data
        .variants
        .iter()
        .enumerate()
        .map(|(i, variant)| {
            let variant_name = &variant.ident;
            let selector = selectors[i];
            match &variant.fields {
                Fields::Unnamed(_) => {
                    quote! {
                        #name::#variant_name(inner) => {
                            let root = libssz_merkle::HashTreeRoot::hash_tree_root(inner, hasher);
                            libssz_merkle::mix_in_selector(hasher, &root, #selector)
                        }
                    }
                }
                Fields::Unit => {
                    quote! {
                        #name::#variant_name => {
                            let root = libssz_merkle::ZERO_HASHES[0];
                            libssz_merkle::mix_in_selector(hasher, &root, #selector)
                        }
                    }
                }
                _ => panic!("Union enum variants must have exactly 0 or 1 fields"),
            }
        })
        .collect();

    quote! {
        impl #impl_generics libssz_merkle::HashTreeRoot for #name #ty_generics #where_clause {
            fn hash_tree_root(&self, hasher: &impl libssz_merkle::Sha256Hasher) -> libssz_merkle::Node {
                match self {
                    #(#variant_arms)*
                }
            }
        }
    }
}

// ── HashTreeRoot40 (EIP-8526) ──

/// Derive `libssz_merkle::merkle8526::HashTreeRoot40` and `Element40`: the 40-byte SHAKE256/320
/// root of EIP-8526.
///
/// The type must say `#[ssz(hash = "shake256_320")]`: the hash function belongs to the type.
/// Every field or option must implement `HashTreeRoot40` as well, so a SHA-256 type, or a raw
/// `[u8; N]` (use `libssz_types::eip8526::ShakeBytes<N>`), is a compile error.
///
/// - A struct is a container: the tree of its field roots.
/// - `#[ssz(progressive_container, active_fields = [...])]` is an EIP-7495 progressive
///   container: its field roots at the active positions and zero chunks in the gaps, merkleized
///   progressively, with the `active_fields` word mixed in.
/// - `#[ssz(enum_behaviour = "union")]` is a `Union`: the root of the option with its position
///   mixed in, the zero chunk for a first unit variant (`None`).
/// - `#[ssz(enum_behaviour = "compatible_union")]` is an EIP-8016 `CompatibleUnion`: every
///   variant holds one value and names its selector, 1 to 127, with `#[ssz(selector = N)]`.
///   The options must be compatible with each other.
///
/// The derive also implements `libssz_merkle::merkle8526::SszSchema40`: `SCHEMA_40` is a
/// constant built from the `SCHEMA_40` of the fields or options, which must implement it too.
/// The field and option types are only known after the expansion, so every derived root first
/// checks the whole schema with `Schema40::validate`, without allocating, and is its error for
/// any value of an illegal type: `Err(Merkle40Error::IncompatibleOptions)` for a compatible union
/// of incompatible options, also one nested in a field, in a list element, or behind the `None`
/// of a union, where no value holds it.
///
/// `#[ssz(transparent)]` is refused: a wrapper of a basic type would not be one itself.
///
/// The expansion names `Option`, `Result` and their variants by their `::core` paths, so items
/// of the same names in the caller's scope do not change the root.
#[proc_macro_derive(HashTreeRoot40, attributes(ssz))]
pub fn derive_hash_tree_root_40(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = &input.ident;
    let attrs = ssz_attrs(&input);
    assert!(
        attrs.hash == Some(HashFunction::Shake256_320),
        "#[derive(HashTreeRoot40)] requires #[ssz(hash = \"shake256_320\")]: the hash function \
         is part of the type (EIP-8526)"
    );
    assert!(
        !attrs.transparent,
        "#[ssz(transparent)] is not supported by #[derive(HashTreeRoot40)]"
    );
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();

    let (shape, schema) = match &input.data {
        Data::Struct(data_struct) => {
            let fields = named_fields(data_struct, "HashTreeRoot40");
            match attrs.active_fields.as_deref() {
                Some(active_fields) => (
                    htr40_progressive_container(fields, active_fields),
                    schema40_progressive_container(fields, active_fields),
                ),
                None => (htr40_container(fields), schema40_container(fields)),
            }
        }
        Data::Enum(data_enum) => {
            if attrs.union_enum {
                (
                    htr40_union(name, data_enum, &attrs.selectors, false),
                    schema40_union(data_enum),
                )
            } else if attrs.compatible_union {
                (
                    htr40_union(name, data_enum, &attrs.selectors, true),
                    schema40_compatible_union(data_enum, &attrs.selectors),
                )
            } else {
                panic!(
                    "HashTreeRoot40 for enums requires #[ssz(enum_behaviour = \"union\")] or \
                     #[ssz(enum_behaviour = \"compatible_union\")]"
                )
            }
        }
        Data::Union(_) => panic!("HashTreeRoot40 cannot be derived for Rust unions"),
    };

    quote! {
        impl #impl_generics libssz_merkle::merkle8526::HashTreeRoot40 for #name #ty_generics
            #where_clause
        {
            fn hash_tree_root_40(
                &self,
            ) -> ::core::result::Result<
                libssz_merkle::merkle8526::Node40,
                libssz_merkle::merkle8526::Merkle40Error,
            > {
                // The whole type must be legal, nested compatible unions included, whichever
                // option, field or element this value holds.
                libssz_merkle::merkle8526::Schema40::validate(
                    &<Self as libssz_merkle::merkle8526::SszSchema40>::SCHEMA_40,
                )?;
                #shape
            }
        }

        impl #impl_generics libssz_merkle::merkle8526::Element40 for #name #ty_generics
            #where_clause
        {
            type Strategy = libssz_merkle::merkle8526::Composite;
        }

        impl #impl_generics libssz_merkle::merkle8526::SszSchema40 for #name #ty_generics
            #where_clause
        {
            const SCHEMA_40: libssz_merkle::merkle8526::Schema40 = #schema;
        }
    }
    .into()
}

/// A `'static` borrow of the schema of a field or option type, a constant.
fn schema40_of(ty: &syn::Type) -> proc_macro2::TokenStream {
    quote! { &<#ty as libssz_merkle::merkle8526::SszSchema40>::SCHEMA_40 }
}

/// `("name", &schema)` per named field, in declaration order. The name is a string literal, the
/// field's identifier without a raw `r#` prefix.
fn schema40_fields(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
) -> Vec<proc_macro2::TokenStream> {
    use syn::ext::IdentExt;
    fields
        .iter()
        .map(|f| {
            let ident = f.ident.as_ref().unwrap();
            let name = syn::LitStr::new(&ident.unraw().to_string(), ident.span());
            let schema = schema40_of(&f.ty);
            quote! { (#name, #schema) }
        })
        .collect()
}

/// The schema of a container.
fn schema40_container(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
) -> proc_macro2::TokenStream {
    let fields = schema40_fields(fields);
    quote! {
        libssz_merkle::merkle8526::Schema40::Container(&[#(#fields,)*])
    }
}

/// The schema of a progressive container: its `active_fields` and its fields.
fn schema40_progressive_container(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
    active_fields: &[bool],
) -> proc_macro2::TokenStream {
    let fields = schema40_fields(fields);
    quote! {
        libssz_merkle::merkle8526::Schema40::ProgressiveContainer {
            active_fields: &[#(#active_fields,)*],
            fields: &[#(#fields,)*],
        }
    }
}

/// The schema of a `Union`: the option of each variant, `None` for a unit variant.
fn schema40_union(data: &syn::DataEnum) -> proc_macro2::TokenStream {
    let options = data.variants.iter().map(|variant| match &variant.fields {
        Fields::Unnamed(f) if f.unnamed.len() == 1 => {
            let schema = schema40_of(&f.unnamed.first().unwrap().ty);
            quote! { ::core::option::Option::Some(#schema) }
        }
        Fields::Unit => quote! { ::core::option::Option::None },
        _ => panic!("union variants must hold one unnamed value"),
    });
    quote! {
        libssz_merkle::merkle8526::Schema40::Union(&[#(#options,)*])
    }
}

/// The schema of a `CompatibleUnion`: each option with its selector.
fn schema40_compatible_union(data: &syn::DataEnum, selectors: &[u8]) -> proc_macro2::TokenStream {
    let options = data
        .variants
        .iter()
        .enumerate()
        .map(|(i, variant)| match &variant.fields {
            Fields::Unnamed(f) if f.unnamed.len() == 1 => {
                let selector = selectors[i];
                let schema = schema40_of(&f.unnamed.first().unwrap().ty);
                quote! { (#selector, #schema) }
            }
            _ => panic!("compatible union variants must hold one unnamed value"),
        });
    quote! {
        libssz_merkle::merkle8526::Schema40::CompatibleUnion(&[#(#options,)*])
    }
}

/// A `hash_tree_root_40` call per named field, in declaration order, `?` on its error.
fn field_root_40_exprs(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
) -> Vec<proc_macro2::TokenStream> {
    fields
        .iter()
        .map(|f| {
            let field_name = f.ident.as_ref().unwrap();
            quote! {
                libssz_merkle::merkle8526::HashTreeRoot40::hash_tree_root_40(&self.#field_name)?
            }
        })
        .collect()
}

/// A container: the tree of the field roots, of as many leaves as fields.
fn htr40_container(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
) -> proc_macro2::TokenStream {
    let roots = field_root_40_exprs(fields);
    let num_fields = fields.len();
    quote! {
        let mut field_roots: [libssz_merkle::merkle8526::Node40; #num_fields] = [#(#roots,)*];
        libssz_merkle::merkle8526::merkleize_in_place_40(
            &mut field_roots,
            ::core::option::Option::None,
        )
    }
}

/// An EIP-7495 progressive container: the field roots on the active positions, zero chunks in
/// the gaps, merkleized progressively, and the `active_fields` word, computed here, mixed in.
fn htr40_progressive_container(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
    active_fields: &[bool],
) -> proc_macro2::TokenStream {
    let mut roots = field_root_40_exprs(fields).into_iter();
    let chunks: Vec<proc_macro2::TokenStream> = active_fields
        .iter()
        .map(|&active| {
            if active {
                roots.next().expect("active count matches field count")
            } else {
                quote! { [0u8; 40] }
            }
        })
        .collect();
    let num_chunks = chunks.len();
    // The `active_fields` word: bit `i` is entry `i`, in a 40-byte chunk.
    let mut word = [0u8; 40];
    for (i, &active) in active_fields.iter().enumerate() {
        if active {
            word[i / 8] |= 1 << (i % 8);
        }
    }
    let word = word.iter();
    quote! {
        const ACTIVE_FIELDS: libssz_merkle::merkle8526::Node40 = [#(#word),*];
        let chunks: [libssz_merkle::merkle8526::Node40; #num_chunks] = [#(#chunks,)*];
        let root = libssz_merkle::merkle8526::merkleize_progressive_40(&chunks)?;
        ::core::result::Result::Ok(
            libssz_merkle::merkle8526::Shake256_320Hasher.hash_pair(&root, &ACTIVE_FIELDS),
        )
    }
}

/// A `Union` (selectors `0..=127`, a first unit variant roots to the zero chunk) or an EIP-8016
/// `CompatibleUnion` (selectors `1..=127`): the option's root with its selector mixed in.
fn htr40_union(
    name: &syn::Ident,
    data: &syn::DataEnum,
    selectors: &[u8],
    compatible: bool,
) -> proc_macro2::TokenStream {
    let mix = if compatible {
        quote! { libssz_merkle::merkle8526::mix_in_selector_40 }
    } else {
        quote! { libssz_merkle::merkle8526::mix_in_union_selector_40 }
    };
    let arms = data.variants.iter().enumerate().map(|(i, variant)| {
        let variant_name = &variant.ident;
        let selector = selectors[i];
        match &variant.fields {
            Fields::Unnamed(_) => quote! {
                #name::#variant_name(inner) => {
                    let root = libssz_merkle::merkle8526::HashTreeRoot40::hash_tree_root_40(inner)?;
                    #mix(&root, #selector)
                }
            },
            Fields::Unit => quote! {
                #name::#variant_name => #mix(&libssz_merkle::merkle8526::ZERO_NODE_40, #selector)
            },
            _ => panic!("union variants must hold one unnamed value"),
        }
    });
    quote! {
        match self {
            #(#arms,)*
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use syn::parse_quote;

    /// A union enum with `count` options, each holding a `u8`.
    fn union_of(count: usize) -> DeriveInput {
        let variants = (0..count).map(|i| quote::format_ident!("V{i}"));
        parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { #(#variants(u8)),* }
        }
    }

    #[test]
    fn union_accepts_legal_shapes() {
        // One option, 128 options (top selector 127), and `None` first followed by a value.
        ssz_attrs(&union_of(1));
        ssz_attrs(&union_of(MAX_UNION_OPTIONS));
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { None, Some(u8) }
        });
    }

    #[test]
    #[should_panic(expected = "at most 128 options, found 129")]
    fn union_rejects_selector_past_127() {
        // 129 options, so the last selector is 128, the first reserved value.
        ssz_attrs(&union_of(MAX_UNION_OPTIONS + 1));
    }

    #[test]
    #[should_panic(expected = "at least one option")]
    fn union_rejects_no_option() {
        ssz_attrs(&union_of(0));
    }

    #[test]
    #[should_panic(expected = "only the first option may be `None`")]
    fn union_rejects_none_after_first() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { Some(u8), None }
        });
    }

    #[test]
    #[should_panic(expected = "as its only option")]
    fn union_rejects_lone_none() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { None }
        });
    }

    #[test]
    #[should_panic(expected = "explicit discriminant")]
    fn union_rejects_discriminant() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { A = 1, B = 0 }
        });
    }

    #[test]
    #[should_panic(expected = "explicit discriminant")]
    fn union_rejects_discriminant_on_value() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            #[repr(u8)]
            enum U { A(u8) = 1, B(u16) }
        });
    }

    #[test]
    #[should_panic(expected = "must hold one unnamed value")]
    fn union_rejects_two_values() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { A(u8, u8), B(u16) }
        });
    }

    #[test]
    #[should_panic(expected = "must hold one unnamed value")]
    fn union_rejects_named_value() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { A { x: u8 }, B(u16) }
        });
    }

    #[test]
    #[should_panic(expected = "must hold one unnamed value")]
    fn union_rejects_empty_tuple() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { A(), B(u16) }
        });
    }

    #[test]
    #[should_panic(expected = "does not combine")]
    fn union_rejects_progressive_container() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union", progressive_container)]
            enum U { A(u8) }
        });
    }

    #[test]
    #[should_panic(expected = "explicit discriminant")]
    fn union_rejects_discriminant_after_first() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            #[repr(u8)]
            enum U { A(u8), B(u16) = 5 }
        });
    }

    #[test]
    #[should_panic(expected = "does not combine")]
    fn union_rejects_transparent() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union", transparent)]
            enum U { A(u8) }
        });
    }

    #[test]
    fn container_accepts_one_field() {
        ssz_attrs(&parse_quote! { struct S { a: u8 } });
        ssz_attrs(&parse_quote! { struct S(u8); });
    }

    #[test]
    #[should_panic(expected = "at least one field")]
    fn container_rejects_no_named_field() {
        ssz_attrs(&parse_quote! { struct S {} });
    }

    #[test]
    #[should_panic(expected = "at least one field")]
    fn container_rejects_unit_struct() {
        ssz_attrs(&parse_quote! { struct S; });
    }

    #[test]
    #[should_panic(expected = "at least one field")]
    fn container_rejects_empty_tuple_struct() {
        ssz_attrs(&parse_quote! { struct S(); });
    }

    #[test]
    fn transparent_keeps_its_own_rule() {
        // The derive rejects this later, with "requires exactly one field".
        ssz_attrs(&parse_quote! {
            #[ssz(transparent)]
            struct W;
        });
    }

    #[test]
    #[should_panic(expected = "at least one field")]
    fn progressive_container_rejects_no_field() {
        ssz_attrs(&parse_quote! {
            #[ssz(progressive_container)]
            struct S {}
        });
    }

    #[test]
    #[should_panic(expected = "applies to enums")]
    fn union_rejects_struct() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            struct S { a: u8 }
        });
    }

    #[test]
    #[should_panic(expected = "duplicate #[ssz(transparent)]")]
    fn duplicate_transparent_is_rejected() {
        ssz_attrs(&parse_quote! {
            #[ssz(transparent, transparent)]
            struct W(u8);
        });
    }

    #[test]
    #[should_panic(expected = "duplicate #[ssz(progressive_container)]")]
    fn duplicate_progressive_container_is_rejected() {
        // The second key sits in its own attribute.
        ssz_attrs(&parse_quote! {
            #[ssz(progressive_container)]
            #[ssz(progressive_container)]
            struct S { a: u8 }
        });
    }

    #[test]
    #[should_panic(expected = "duplicate #[ssz(active_fields)]")]
    fn duplicate_active_fields_is_rejected() {
        // Without the check, the second list would silently replace the first.
        ssz_attrs(&parse_quote! {
            #[ssz(progressive_container, active_fields = [1, 0, 1], active_fields = [1, 1])]
            struct S { a: u8, b: u8 }
        });
    }

    #[test]
    #[should_panic(expected = "duplicate #[ssz(enum_behaviour)]")]
    fn duplicate_enum_behaviour_is_rejected() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union", enum_behaviour = "union")]
            enum U { A(u8) }
        });
    }

    /// A struct with `count` `u8` fields and the given `#[ssz(...)]` attribute.
    fn struct_of(attr: proc_macro2::TokenStream, count: usize) -> DeriveInput {
        let fields = (0..count).map(|i| quote::format_ident!("f{i}"));
        parse_quote! {
            #[ssz(#attr)]
            struct S { #(#fields: u8),* }
        }
    }

    #[test]
    fn progressive_container_resolves_active_fields() {
        // Omitted, every field is active, from 1 field up to 256.
        let attrs = ssz_attrs(&struct_of(quote!(progressive_container), 1));
        assert_eq!(attrs.active_fields, Some(vec![true]));
        let attrs = ssz_attrs(&struct_of(quote!(progressive_container), 256));
        assert_eq!(attrs.active_fields, Some(vec![true; 256]));
        // Given, it is kept as written.
        let attrs = ssz_attrs(&struct_of(
            quote!(progressive_container, active_fields = [1, 0, 1]),
            2,
        ));
        assert_eq!(attrs.active_fields, Some(vec![true, false, true]));
        // Other containers have none.
        assert_eq!(ssz_attrs(&struct_of(quote!(), 2)).active_fields, None);
    }

    #[test]
    #[should_panic(expected = "active_fields must not end in 0")]
    fn progressive_container_rejects_trailing_inactive_field() {
        ssz_attrs(&struct_of(
            quote!(progressive_container, active_fields = [1, 0]),
            1,
        ));
    }

    #[test]
    #[should_panic(expected = "has 2 active entries but the struct has 1 fields")]
    fn progressive_container_rejects_too_many_active_entries() {
        ssz_attrs(&struct_of(
            quote!(progressive_container, active_fields = [1, 1]),
            1,
        ));
    }

    #[test]
    #[should_panic(expected = "has 1 active entries but the struct has 2 fields")]
    fn progressive_container_rejects_too_few_active_entries() {
        ssz_attrs(&struct_of(
            quote!(progressive_container, active_fields = [0, 1]),
            2,
        ));
    }

    #[test]
    #[should_panic(expected = "at most 256 active_fields entries, found 257")]
    fn progressive_container_rejects_257_active_fields_entries() {
        // 256 inactive slots, then the one field.
        let entries = (0..257).map(|i| if i < 256 { quote!(0) } else { quote!(1) });
        ssz_attrs(&struct_of(
            quote!(progressive_container, active_fields = [#(#entries),*]),
            1,
        ));
    }

    #[test]
    #[should_panic(expected = "at most 256 active_fields entries, found 257")]
    fn progressive_container_rejects_257_fields_without_active_fields() {
        // Omitted `active_fields` stands for one entry per field, so the cap still applies.
        ssz_attrs(&struct_of(quote!(progressive_container), 257));
    }

    #[test]
    #[should_panic(expected = "#[ssz(progressive_container)] applies to structs")]
    fn progressive_container_rejects_enum() {
        ssz_attrs(&parse_quote! {
            #[ssz(progressive_container)]
            enum E { A(u8) }
        });
    }

    #[test]
    #[should_panic(expected = "structs with named fields")]
    fn progressive_container_rejects_tuple_struct() {
        ssz_attrs(&parse_quote! {
            #[ssz(progressive_container)]
            struct S(u8);
        });
    }

    #[test]
    fn hash_is_parsed() {
        let attrs = ssz_attrs(&parse_quote! {
            #[ssz(hash = "shake256_320")]
            struct S { a: u8 }
        });
        assert_eq!(attrs.hash, Some(HashFunction::Shake256_320));
        let attrs = ssz_attrs(&parse_quote! {
            #[ssz(hash = "sha256")]
            struct S { a: u8 }
        });
        assert_eq!(attrs.hash, Some(HashFunction::Sha256));
        assert_eq!(ssz_attrs(&parse_quote! { struct S { a: u8 } }).hash, None);
    }

    #[test]
    #[should_panic(expected = "unknown #[ssz(hash = \"keccak\")]")]
    fn unknown_hash_is_rejected() {
        ssz_attrs(&parse_quote! {
            #[ssz(hash = "keccak")]
            struct S { a: u8 }
        });
    }

    #[test]
    #[should_panic(expected = "duplicate #[ssz(hash)]")]
    fn duplicate_hash_is_rejected() {
        ssz_attrs(&parse_quote! {
            #[ssz(hash = "shake256_320", hash = "shake256_320")]
            struct S { a: u8 }
        });
    }

    #[test]
    fn compatible_union_reads_selectors() {
        let attrs = ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "compatible_union", hash = "shake256_320")]
            enum U {
                #[ssz(selector = 3)]
                A(u8),
                #[ssz(selector = 1)]
                B(u16),
                #[ssz(selector = 127)]
                C(u32),
            }
        });
        assert!(attrs.compatible_union);
        assert_eq!(attrs.selectors, vec![3, 1, 127]);
        let attrs = ssz_attrs(&union_of(3));
        assert_eq!(attrs.selectors, vec![0, 1, 2]);
    }

    #[test]
    #[should_panic(expected = "selector 0 of `A` is outside 1..=127")]
    fn compatible_union_rejects_selector_0() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "compatible_union")]
            enum U { #[ssz(selector = 0)] A(u8) }
        });
    }

    #[test]
    #[should_panic(expected = "selector 128 of `A` is outside 1..=127")]
    fn compatible_union_rejects_selector_128() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "compatible_union")]
            enum U { #[ssz(selector = 128)] A(u8) }
        });
    }

    #[test]
    #[should_panic(expected = "selector 2 is given twice")]
    fn compatible_union_rejects_duplicate_selector() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "compatible_union")]
            enum U { #[ssz(selector = 2)] A(u8), #[ssz(selector = 2)] B(u16) }
        });
    }

    #[test]
    #[should_panic(expected = "needs #[ssz(selector = N)]")]
    fn compatible_union_requires_selectors() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "compatible_union")]
            enum U { #[ssz(selector = 1)] A(u8), B(u16) }
        });
    }

    #[test]
    #[should_panic(expected = "must hold one unnamed value")]
    fn compatible_union_rejects_none() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "compatible_union")]
            enum U { #[ssz(selector = 1)] None, #[ssz(selector = 2)] B(u16) }
        });
    }

    #[test]
    #[should_panic(expected = "at least one option")]
    fn compatible_union_rejects_no_option() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "compatible_union")]
            enum U {}
        });
    }

    #[test]
    #[should_panic(expected = "only a compatible union")]
    fn union_rejects_variant_selector() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { #[ssz(selector = 1)] A(u8), B(u16) }
        });
    }

    #[test]
    #[should_panic(expected = "duplicate #[ssz(enum_behaviour)]")]
    fn union_and_compatible_union_are_exclusive() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union", enum_behaviour = "compatible_union")]
            enum U { A(u8) }
        });
    }

    #[test]
    #[should_panic(expected = "not supported on field `x` of `S`")]
    fn field_attribute_is_rejected() {
        ssz_attrs(&parse_quote! {
            #[ssz(hash = "shake256_320")]
            struct S { #[ssz(skip)] x: u8 }
        });
    }

    #[test]
    #[should_panic(expected = "not supported on field `0` of variant `U::A`")]
    fn variant_field_attribute_is_rejected() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "compatible_union")]
            enum U { #[ssz(selector = 1)] A(#[ssz(selector = 2)] u8) }
        });
    }

    #[test]
    #[should_panic(expected = "not supported on field `0` of variant `U::B`")]
    fn union_variant_field_attribute_is_rejected() {
        ssz_attrs(&parse_quote! {
            #[ssz(enum_behaviour = "union")]
            enum U { None, B(#[ssz(transparent)] u8) }
        });
    }

    #[test]
    fn other_field_attributes_are_kept() {
        ssz_attrs(&parse_quote! {
            #[ssz(hash = "shake256_320")]
            struct S { #[doc = "x"] #[allow(unused)] x: u8 }
        });
    }
}
