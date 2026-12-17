module

public import Mathlib

@[expose] public section

/-!
# Kalai's 3^d conjecture in dimension five: the statements

This file is the complete statement surface of the formalization. It imports only Mathlib and
restates every definition the main theorems depend on, so a reader can audit the claims without
reading the proof. `Solution.lean` provides the same declarations from the `KalaiD5` library, and
`lake comparator` checks that the two agree and that the proofs use only the standard axioms.

* `PolytopeSet`, `FullDim`, `CentralAt`: polytopes as convex hulls of finite sets, full
  dimension, and central symmetry about a point.
* `IsFaceOf`, `Face`, `faceCount`: faces are the convex extreme subsets of `P` (including `∅` and
  `P`), and `faceCount P` is the number of nonempty faces, `P` included.
* `HannerIn`, `Hanner`, `StdHanner`: Hanner polytopes, built from centred segments by products
  and free sums, in an intrinsic form and in the standard coordinate form.

The main theorems are `kalai_d5_bound` (every centrally symmetric 5-polytope has at least
`3^5 = 243` nonempty faces) and `kalai_d5_equality` / `kalai_d5_equality_std` (equality holds
exactly for Hanner polytopes). The four `cube3` theorems are a sanity check of the face count on
the 3-cube, which has `27 = 3^3` nonempty faces, and
`exists_polytope_faceCount_eq_two_hundred_forty_three` shows that the bound `243` is attained.
-/

open Set

namespace KalaiD5

/-- The ambient space `ℝ⁵` of the main theorem. -/
abbrev E5 : Type := EuclideanSpace ℝ (Fin 5)

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `P` is a polytope: the convex hull of a finite set. -/
def PolytopeSet (P : Set E) : Prop :=
  ∃ S : Finset E, P = convexHull ℝ (S : Set E)

/-- `P` is full-dimensional: its affine span is the whole space. -/
def FullDim (P : Set E) : Prop :=
  affineSpan ℝ P = ⊤

/-- `P` is centrally symmetric about `c`: the point reflection `x ↦ 2c - x` maps `P` into `P`. -/
def CentralAt (c : E) (P : Set E) : Prop :=
  ∀ x ∈ P, AffineEquiv.pointReflection ℝ c x ∈ P

/-- `F` is a (geometric) face of `P`: a convex extreme subset. Includes `∅` and, for convex `P`,
`P` itself. -/
structure IsFaceOf (F P : Set E) : Prop where
  /-- A face is convex. -/
  convex : Convex ℝ F
  /-- A face is an extreme subset: it contains both ends of any open segment of `P` it meets. -/
  isExtreme : IsExtreme ℝ P F

/-- The faces of `P`. Elements are the subsets themselves, so distinct supporting functionals
exposing the same subset give the same face. -/
structure Face (P : Set E) where
  /-- The underlying subset of a face. -/
  carrier : Set E
  /-- The underlying subset is a face of `P`. -/
  isFaceOf : IsFaceOf carrier P

namespace Face
variable {P : Set E}

instance : SetLike (Face P) E where
  coe := Face.carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; congr

/-- Faces are ordered by inclusion. -/
instance : PartialOrder (Face P) := .ofSetLike (Face P)

end Face

/-- `s(P)`: the number of nonempty faces of `P`, including `P` itself. A polytope has finitely many
faces (`KalaiD5.PolytopeSet.finite_face`), so this is the usual face count. -/
noncomputable def faceCount (P : Set E) : ℕ :=
  Nat.card {F : Face P // (F : Set E).Nonempty}

end Defs

section
open scoped Pointwise

section Hanner

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `HannerIn V A`: `A` is a geometric Hanner polytope spanning the subspace `V` of `E`.
Products and free sums are formed in complementary subspaces of `E`. -/
inductive HannerIn : Submodule ℝ E → Set E → Prop
  /-- The zero-dimensional unit: the one-point polytope `{0}`, spanning `⊥`. -/
  | zero : HannerIn ⊥ {0}
  /-- The centred segment `[-v, v]`, spanning the line `ℝ ∙ v`. -/
  | interval {v : E} (hv : v ≠ 0) : HannerIn (ℝ ∙ v) (segment ℝ (-v) v)
  /-- Cartesian product in complementary subspaces, realised inside `E` as `A + B`. -/
  | prod {V W : Submodule ℝ E} {A B : Set E} (hA : HannerIn V A) (hB : HannerIn W B)
      (hVW : Disjoint V W) : HannerIn (V ⊔ W) (A + B)
  /-- Free sum in complementary subspaces, realised inside `E` as `conv (A ∪ B)`. -/
  | freeSum {V W : Submodule ℝ E} {A B : Set E} (hA : HannerIn V A) (hB : HannerIn W B)
      (hVW : Disjoint V W) : HannerIn (V ⊔ W) (convexHull ℝ (A ∪ B))

/-- `P` is a (full-dimensional) geometric Hanner polytope in `E`. -/
def Hanner (P : Set E) : Prop :=
  HannerIn ⊤ P

/-! #### The standard recursive family -/

/-- The linear append equivalence `(Fin n → ℝ) × (Fin m → ℝ) ≃ₗ[ℝ] (Fin (n + m) → ℝ)`. -/
def finAppendLinearEquiv (n m : ℕ) : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (n + m) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

/-- The standard recursive Hanner polytopes in `Fin n → ℝ`: `{0}` in dimension zero, `[-1, 1]`
in dimension one, closed under products and free sums glued by `finAppendLinearEquiv`. -/
inductive StdHanner : (n : ℕ) → Set (Fin n → ℝ) → Prop
  /-- The one-point polytope in dimension zero. -/
  | point : StdHanner 0 {0}
  /-- The centred segment `[-1, 1]` in dimension one. -/
  | interval : StdHanner 1 (Set.Icc (-1) 1)
  /-- The Cartesian product `A × B`, glued into `Fin (n + m) → ℝ`. -/
  | prod {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)} (hA : StdHanner n A)
      (hB : StdHanner m B) : StdHanner (n + m) (finAppendLinearEquiv n m '' (A ×ˢ B))
  /-- The free sum `conv ((A × {0}) ∪ ({0} × B))`, glued into `Fin (n + m) → ℝ`. -/
  | freeSum {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)} (hA : StdHanner n A)
      (hB : StdHanner m B) :
      StdHanner (n + m)
        (finAppendLinearEquiv n m '' convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)))

end Hanner

end

/-! ### Sanity check: the 3-cube -/

/-- The cube `[-1, 1]³ ⊆ ℝ³`, as an iterated product of three segments. -/
def cube3 : Set (ℝ × ℝ × ℝ) := Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)

/-- The 3-cube is a polytope. -/
theorem polytopeSet_cube3 : PolytopeSet cube3 := by
  sorry

/-- The 3-cube is full-dimensional. -/
theorem fullDim_cube3 : FullDim cube3 := by
  sorry

/-- The 3-cube is centrally symmetric about the origin. -/
theorem centralAt_cube3 : CentralAt 0 cube3 := by
  sorry

/-- The 3-cube has `27` nonempty faces. -/
theorem faceCount_cube3 : faceCount cube3 = 27 := by
  sorry

/-! ### The targets -/

/-- **Kalai's bound in dimension five.** Every centrally symmetric, full-dimensional
polytope `P ⊆ ℝ⁵` with centre `c` has at least `243` nonempty faces, counting `P` itself. -/
theorem kalai_d5_bound (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) : 243 ≤ faceCount P := by
  sorry

/-- **Equality case.** For a centrally symmetric,
full-dimensional polytope `P ⊆ ℝ⁵` with centre `c`, `P` has exactly `243` nonempty faces iff the
centred copy `P - c` is a geometric Hanner polytope (intrinsic form `Hanner`). -/
theorem kalai_d5_equality (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) : faceCount P = 243 ↔ Hanner ((fun x => x - c) '' P) := by
  sorry

/-- **Equality case, standard form.** For a centrally
symmetric, full-dimensional polytope `P ⊆ ℝ⁵` with centre `c`, `P` has exactly `243` nonempty
faces iff `P - c` is the image of a standard Hanner polytope `H ⊆ ℝ⁵` under an invertible linear
map. -/
theorem kalai_d5_equality_std (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) :
    faceCount P = 243 ↔ ∃ (e : (Fin 5 → ℝ) ≃ₗ[ℝ] E5) (H : Set (Fin 5 → ℝ)),
      StdHanner 5 H ∧ (fun x => x - c) '' P = e '' H := by
  sorry

/-- **The bound is attained.** Some centrally symmetric, full-dimensional polytope in `ℝ⁵` has
exactly `243` nonempty faces (for instance the 5-cube). -/
theorem exists_polytope_faceCount_eq_two_hundred_forty_three :
    ∃ (P : Set E5) (c : E5), PolytopeSet P ∧ FullDim P ∧ CentralAt c P ∧ faceCount P = 243 := by
  sorry

end KalaiD5
