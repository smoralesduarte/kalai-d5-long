module

public import Mathlib

@[expose] public section

/-!
# Cyclic sign changes

The cyclic sign-change count `cyclicSignChanges` of a sign pattern, used in the local sign lemma.

Signs take values in `Bool`, and `i + 1` is the cyclic successor in `Fin n`.
-/

namespace KalaiD5

/-- The number `ch(s)` of cyclic sign changes of `s : Fin n → Bool`: the number of indices `i`
with `s i ≠ s (i + 1)`, where `i + 1` is the cyclic successor in `Fin n`. -/
def cyclicSignChanges {n : ℕ} [NeZero n] (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => s i ≠ s (i + 1))).card

end KalaiD5
