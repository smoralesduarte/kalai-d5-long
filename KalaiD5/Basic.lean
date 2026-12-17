module

public import Mathlib

@[expose] public section

/-!
# Kalai's bound in dimension five: ambient space

Fixes the ambient space `ℝ⁵` of the main theorem.
-/

namespace KalaiD5

/-- The ambient space `ℝ⁵` of the main theorem. -/
abbrev E5 : Type := EuclideanSpace ℝ (Fin 5)

end KalaiD5
