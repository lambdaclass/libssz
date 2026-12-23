# Releasing libssz

libssz is released as four crates that always share one version: `libssz-derive`, `libssz`,
`libssz-merkle` and `libssz-types`. They are published to [crates.io](https://crates.io/crates/libssz),
and their archives are attached to [GitHub Releases](https://github.com/lambdaclass/libssz/releases).

A release is cut as a **release candidate** (`vX.Y.Z-rc.N`), tested, and then **promoted** to the
final version (`vX.Y.Z`). Candidates never reach crates.io, where a version can be yanked but never
replaced.

| Workflow | Trigger | Result |
| --- | --- | --- |
| [Release](.github/workflows/release.yml) | push of a `vX.Y.Z-rc.N` tag | GitHub pre-release with the four `.crate` archives and `Cargo.lock`, all attested, and their `SHA256SUMS` |
| | manual run, given a `vX.Y.Z-rc.N` tag | nothing: a dry run of pushing that tag on the chosen ref |
| [Publish to crates.io](.github/workflows/publish.yml) | a pre-release promoted to a final release | the four crates on crates.io |
| | manual run, given a `vX.Y.Z` tag | the crates of that release that are missing from crates.io |

## Publishing order

`libssz-derive` → `libssz` → `libssz-merkle` → `libssz-types`

crates.io accepts a crate only when its dependencies are already there. The other three crates
depend on `libssz-derive` (for the `verif-example` feature), so it goes first. Its own tests use
`libssz` and `libssz-merkle`, which would close a cycle, so those two dev-dependencies have a `path`
and no `version`: Cargo drops them from the published manifest. The Release workflow rejects a
version there.

## Cutting a release

You need `cargo` 1.90 or later, `jq` and the [GitHub CLI](https://cli.github.com/).

### 1. Create the release branch

```bash
git fetch origin --tags
git switch -c release/vX.Y.Z origin/main
```

### 2. Bump the version

The version is in the four `crates/*/Cargo.toml`, and in every manifest that depends on them:
`benches`, `examples`, `property-tests`, `spec-tests` and `fuzz`. Leave the two dev-dependencies of
`libssz-derive` without a version.

```bash
export OLD=$(sed -n 's/^version = "\(.*\)"/\1/p' crates/ssz/Cargo.toml)
export NEW=X.Y.Z
git grep -lF "\"$OLD\"" -- '*Cargo.toml' \
  | xargs perl -pi -e 's/^((?:version|libssz[\w-]*) = .*?)"\Q$ENV{OLD}\E"/$1"$ENV{NEW}"/'
```

Check the result:

```bash
git grep -nE '^(version|libssz[a-z_-]*) = ' -- '*Cargo.toml' | grep -F "\"$OLD\""   # must print nothing
.github/scripts/check-release-version.sh "$NEW"                                     # must pass
```

Commit, push the branch, and open a pull request from `release/vX.Y.Z` to `main` right away, titled
`chore: release vX.Y.Z`. CI runs on pull requests and on `main`, so without one nothing tests the
branch. Do not merge it yet.

### 3. Pass the pre-release gate

Every item must hold on the commit you are about to tag.

- [ ] CI, Fuzz and Security are green on the pull request. They test the branch merged with `main`,
      so if `main` has moved since the branch was cut, also run `make ci` on the branch itself.
- [ ] The proofs hold, with only Lean's standard axioms: `make -C verification proofs`.
- [ ] The differential tests pass: `make -C verification difftest`, on an x86-64 machine with the SHA
      extensions and on an AArch64 one. Each covers a different SHA-256 kernel.
- [ ] The axioms check passes its own tests: `make -C verification test-scripts`. The Verification
      workflow runs this and the proofs, but on its own only when `verification/` changes: use
      **Actions → Verification → Run workflow** on `release/vX.Y.Z`.
- [ ] The Lean model matches the Rust code. With Charon and Aeneas at the versions in
      [`verification/README.md`](verification/README.md#versions), run `make -C verification extract`,
      then `git diff --exit-code verification/lean`.
- [ ] The archives contain only manifests, the README and Rust sources:

  ```bash
  for crate in libssz-derive libssz libssz-merkle libssz-types; do
    echo "== $crate"; cargo package --list --package "$crate"
  done
  ```

- [ ] The crates build from their archives:

  ```bash
  cargo publish --dry-run --package libssz-derive --package libssz \
    --package libssz-merkle --package libssz-types
  ```

  Pass the four in one command. Cargo then builds each archive against the others. One at a time,
  a crate is built against what crates.io has, which is the previous release, so the dry run of a
  new version fails for every crate but `libssz-derive`.
- [ ] `no_std` and the minimum Rust version. The manifests declare no `rust-version`. The crates
      build with Rust 1.88 and not with 1.87 (they use `as_chunks`):

  ```bash
  cargo +1.88.0 check -p libssz-derive -p libssz -p libssz-merkle -p libssz-types --all-features
  for target in thumbv7m-none-eabi riscv64imac-unknown-none-elf; do
    cargo check -p libssz -p libssz-merkle -p libssz-types --no-default-features --features alloc \
      --target "$target"
  done
  ```

  If a release raises the minimum, update this file and say so in the release notes.
- [ ] The dry run of the tag is green: **Actions → Release → Run workflow** on `release/vX.Y.Z`, with
      `rc_tag` set to `vX.Y.Z-rc.1`. Its summary shows the pre-release that the tag would create.

### 4. Tag the candidate

```bash
git tag vX.Y.Z-rc.1
git push origin vX.Y.Z-rc.1
```

The Release workflow checks the tag against the manifests, packages the four crates, rejects any
unexpected file in an archive, attests the assets, and creates the pre-release.

### 5. Test the candidate

- [ ] Verify the assets as a user would:

  ```bash
  gh release download vX.Y.Z-rc.N -R lambdaclass/libssz -D candidate && cd candidate
  sha256sum --check SHA256SUMS
  for file in *.crate Cargo.lock; do gh attestation verify "$file" -R lambdaclass/libssz; done
  ```

- [ ] Point `ethlambda` at the candidate and run its test suite. In its `Cargo.toml`, use the
      `[dependencies]` lines under *Quick Upgrade* in the notes of the pre-release.
- [ ] Build a `no_std` or zkVM consumer against it, with `default-features = false`.
- [ ] Run `make bench` on the hardware that the release notes will quote.

If something needs a fix, commit it to `release/vX.Y.Z`, go through the gate again and tag
`vX.Y.Z-rc.2`. Never move a candidate tag.

### 6. Promote the candidate

Write the final [release notes](#release-notes) to `notes.md` first. Then put the final tag on the
commit that was tested, and turn the pre-release into the final release:

```bash
RC=vX.Y.Z-rc.N
FINAL=${RC%-rc.*}
git fetch origin --tags
git tag "$FINAL" "$RC^{commit}"
git push origin "$FINAL"
gh release edit "$RC" -R lambdaclass/libssz --tag "$FINAL" --verify-tag \
  --title "libssz $FINAL" --notes-file notes.md --prerelease=false --latest
```

> [!CAUTION]
> The last command publishes to crates.io, which cannot be undone.

The Publish workflow starts when the release stops being a pre-release. Before the first upload it
checks that:

- the manifests match the final tag;
- the attached archives were attested by the Release workflow, on the commit of the final tag;
- the four crates build, and packaging them again gives the same bytes as those archives. This uses the
  attached `Cargo.lock`, since every archive contains the dependency versions it was packaged with.

A second job, which holds the crates.io token and compiles nothing, then publishes the crates in order
with the same Rust version. It compares every crate with the candidate's archive right before the
upload, and compares what crates.io serves before it goes on to the next one.

Compiler and Cargo warnings do not stop either job. The toolchain action sets no `RUSTFLAGS`, but by
default it sets `CARGO_BUILD_WARNINGS=deny`, so the workflow passes `build-warnings: warn`. Otherwise
a lint added by a new Rust version could block the promotion of a tested candidate.

Afterwards:

- [ ] The Publish run is green: `gh run list -R lambdaclass/libssz --workflow publish.yml --limit 1`.
- [ ] A new project builds with the release:
      `cargo add libssz@X.Y.Z libssz-derive@X.Y.Z libssz-merkle@X.Y.Z libssz-types@X.Y.Z && cargo build`.
- [ ] [docs.rs](https://docs.rs/libssz) has built the four crates.

### 7. Merge the release branch back into `main`

Merge the pull request from step 2. Until then `main` has the previous version, and lacks any fix
made on the release branch.

The next changelog starts at the commit of `main` where this release branch was cut. The merge lands
after it, as one squashed commit, so the next changelog lists `chore: release vX.Y.Z` even though its
changes are already in this release. Leave it out of the written blocks of those notes.

## Release notes

The notes have nine blocks, ordered by how urgently a user needs them. A reader should be able to
decide whether to upgrade from the first three. The Release workflow generates three blocks, and you
write the other six before promoting.

| # | Block | Source |
| --- | --- | --- |
| | Release Candidate banner | generated, candidates only |
| 1 | Executive summary: 2 to 4 sentences, no heading | written |
| 2 | `## Upgrade Priority & Compatibility` | written |
| 3 | `## Before You Upgrade` | written |
| 4 | `## Highlights` | written |
| 5 | `## Quick Upgrade` | generated, edited at promotion |
| 6 | `## Crates, Tarballs & Verification` | generated |
| 7 | `## What Changed` | written |
| 8 | `## Formal Verification & Known Limitations` | written |
| 9 | `## Full Changelog & Contributors` | generated |

Start from the generated notes, which already name the final version after this:

```bash
RC=vX.Y.Z-rc.N
gh release view "$RC" -R lambdaclass/libssz --json body --jq .body | sed "s/$RC/${RC%-rc.*}/g" > notes.md
```

Then remove the banner, replace the `[dependencies]` lines of *Quick Upgrade* with the ones in the
template, and add the written blocks:

- **Executive summary.** The headline change, whether the release is semver-compatible, and whether
  users have to migrate. Before 1.0, a minor version may break.
- **Upgrade priority.** One row per kind of user. A security fix or a wrong root or encoding sets the
  highest priority.
- **Before you upgrade.** One alert per breaking change: `[!WARNING]` when code stops compiling or
  when encodings, roots or accepted inputs change, `[!IMPORTANT]` for the rest, such as a higher
  minimum Rust version. Start from the *Breaking Changes* group of the changelog. If there are none,
  say so in one line.
- **Highlights.** Only numbers measured on this release, with the hardware and the command. No
  adjectives in their place.
- **What changed.** What users will notice, with the pull request, and not a list of commits. Drop the
  groups with no changes.
- **Formal verification.** Take the number of theorems from the last line of
  `make -C verification proofs`, and the pinned versions and the divergences from
  [`verification/README.md`](verification/README.md). The proofs cover the Lean translation of the
  code, so link [what has to be trusted](verification/README.md#what-has-to-be-trusted) and what is
  [out of scope](verification/README.md#out-of-scope) instead of calling the library "fully verified".

Keep the space in `> [!WARNING]`, and a blank line between alerts.

````markdown
<Headline change.> <Semver-compatible with vPREV, or breaking.> <Whether users have to migrate.>

## Upgrade Priority & Compatibility

| User | Priority | Compatibility | Action |
| --- | --- | --- | --- |
| `ethlambda` | <priority> | <version tested> | <action> |
| `no_std` / zkVM | <priority> | <targets tested> | <action> |
| `ethereum_types` feature | <priority> | `ethereum-types` <version> | <action> |
| Every other user | <priority> | Rust <minimum version> or later | <action> |

## Before You Upgrade

> [!WARNING]
> **<What breaks>** (#<PR>)
> - **Who is affected:** <types, functions or inputs>.
> - **Before:** `<old code or behavior>`
> - **After:** `<new code or behavior>`
> - **Migration:** <what to change>.

## Highlights

- **<Improvement>:** <before> to <after> (<benchmark>, <hardware>).

## Quick Upgrade

```toml
[dependencies]
libssz = "X.Y.Z"
libssz-derive = "X.Y.Z"
libssz-merkle = "X.Y.Z"
libssz-types = "X.Y.Z"
```

<!-- generated: the no_std line, and Crates, Tarballs & Verification -->

## What Changed

### Codec
### Merkleization & SIMD
### Derive
### Formal Verification
### Security & Hardening

- <What users will notice> (#<PR>)

## Formal Verification & Known Limitations

- **Proven:** <N> theorems against the EthLib specification, using only the axioms `propext`,
  `Classical.choice` and `Quot.sound`.
- **Versions:** EthLib `<commit>`, Aeneas `<commit>`, Lean `<version>`.
- **Proven divergences from the specification:** <input or value, and what libssz does with it>.
- **Known limitations:** <what is trusted, out of scope or unsupported>.

<!-- generated: Full Changelog & Contributors -->
````

## Troubleshooting

**The Release run failed after the tag was pushed.** If the cause was temporary, use **Re-run failed
jobs**, which keeps the archives that were already packaged. **Re-run all jobs** packages again with a
new `Cargo.lock`, and the run fails if that changes a file of an existing pre-release: they may have
been tested. If the fix needs a commit, or the files have to change, tag the next candidate.

**The tag names the wrong version.** The first job fails and nothing is created. Delete the tag
(`git push origin :refs/tags/vX.Y.Z-rc.N`), fix the branch and tag again.

**The Publish run did not start.** It starts only when a release stops being a pre-release. Check that
the release is final, then use **Actions → Publish to crates.io → Run workflow** with
`tag` set to `vX.Y.Z`. It refuses a draft or a pre-release.

**The Publish run stopped before the first upload.** Nothing was published, and the final tag can still
change:

- *The final tag is on the wrong commit.* The attestation check fails. Move the tag to the tested commit
  (`git tag -f vX.Y.Z "vX.Y.Z-rc.N^{commit}" && git push -f origin vX.Y.Z`) and start the workflow by
  hand.
- *The archives are not the same bytes as the candidate's.* This happens when a Cargo version released
  after the candidate packages differently. Tag the next candidate on the same commit, replace the
  assets of the final release with the ones of that candidate, and start the workflow by hand:

  ```bash
  gh release download vX.Y.Z-rc.N -R lambdaclass/libssz -D candidate && cd candidate
  gh release upload vX.Y.Z *.crate Cargo.lock SHA256SUMS -R lambdaclass/libssz --clobber
  ```

**The Publish run stopped between two crates.** Use **Re-run failed jobs**, which keeps the Rust version
of the first attempt. It skips the crates that crates.io already has. If the remaining crates cannot be published without a code change, yank the ones that were, and
release the next patch version. Never move a final tag once a crate of that version is on crates.io.

**crates.io serves a different archive from the release.** The run stops there, before the crates that
depend on it. The same bytes were compared right before the upload, so this should not happen. Yank
the crates that were published and investigate.

## Rolling back a release

A version on crates.io cannot be deleted, replaced or reused. The way back is to yank it and release
the next patch version.

Yank a version that computes wrong encodings or roots, accepts input it must reject, has a security
problem, or does not build. Do not yank for a missing feature or a slower benchmark. Yanking stops new
projects from choosing the version, while projects with it in their `Cargo.lock` keep building.

1. Yank the four crates, dependents first, so that no crate is left without its dependencies. This
   needs a crates.io owner:

   ```bash
   for crate in libssz-types libssz-merkle libssz libssz-derive; do
     cargo yank --version X.Y.Z "$crate"
   done
   ```

   `cargo yank --undo` reverts it.

2. Make the previous release the latest one again, and open the notes of the yanked one with a
   `> [!CAUTION]` alert that says what is wrong, who is affected and which version to use:

   ```bash
   gh release edit vPREV -R lambdaclass/libssz --latest
   gh release edit vX.Y.Z -R lambdaclass/libssz --notes-file notes.md
   ```

3. Fix the problem on `release/vX.Y.(Z+1)`, cut from `vX.Y.Z` if `main` has changes that should not
   ship with it, and go through this whole procedure again.

4. For a security problem, publish a
   [GitHub security advisory](https://github.com/lambdaclass/libssz/security/advisories) with the
   affected versions once the fix is on crates.io. Until then, follow the
   [security policy](.github/SECURITY.md) and keep the details private.

Users who need the previous version meanwhile can pin it: `libssz = "=X.Y.W"`, and the same for the
other three crates.
