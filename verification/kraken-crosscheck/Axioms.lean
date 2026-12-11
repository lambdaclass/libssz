import KrakenCrossCheck

/-! The theorems of the cross-check depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`): no `sorry`, no `axiom`, and no `bv_decide` or
`native_decide`, which would add trust in Lean's compiler. `../scripts/check_axioms.py` reads
this file's output and fails otherwise. -/

open Libssz.KrakenCrossCheck

-- The bridge between the two representations loses nothing.
#print axioms toBV_ofBV
#print axioms ofBV_toBV

-- The two definitions of each instruction are the same function.
#print axioms add_epi32_eq
#print axioms shuffle_epi32_eq
#print axioms alignr_epi8_eq
#print axioms sha256msg1_eq
#print axioms sha256msg2_eq
#print axioms sha256rnds2_eq

-- Running the instruction in Kraken's interpreter gives our model's value.
#print axioms paddd_interp
#print axioms pshufd_interp
#print axioms palignr_interp
#print axioms sha256msg1_interp
#print axioms sha256msg2_interp
#print axioms sha256rnds2_interp
