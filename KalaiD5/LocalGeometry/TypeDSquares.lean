module

public import KalaiD5.LocalGeometry.ProductTypeFaces

@[expose] public section

/-!
# Squares of the type `D = Δ₂ × Δ₂`

The six prism ridges of `D` omit a row or a column, and at most two of a row's three squares
have triangular link.

Write `f₀ K = (extremePoints ℝ (K : Set E)).ncard` and call a face of rank `3` with four vertices a
quadrilateral. For a polytope `X` of type `D`:
* (a) every face of rank `4` contains exactly three quadrilaterals;
* (b) if `R, R₁, R₂` are faces of rank `4` with `R₁ ≠ R₂`, `R₁ ≠ R`, `R₂ ≠ R`, and quadrilaterals
  `C₁ ≤ R ⊓ R₁`, `C₂ ≤ R ⊓ R₂` exist, then every vertex of `X` lies in `R₁` or in `R₂`.

`CombEquiv.typeD_squares` is proved like `CombEquiv.typeA_ridges`: the two finite facts about pairs
`(I, J)` of nonempty subsets of `{0, 1, 2}` are proved by `decide` on `WithBot (PairFace 2 2)` (no
`native_decide`), and transported to `X` by a pair description of its face poset
(`exists_pairIso_of_combEquiv`, `rank_eq_rkB`, `ncard_extremePoints_eq_f0B`, `natCard_face_eq`);
a vertex `x` is read through its singleton face, of rank `1` (`Face.rank_eq_one_iff`).
-/

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### The finite facts about pairs of subsets -/

section Finite

private theorem typeD_card_squares_in_ridge :
    ∀ w : WithBot (PairFace 2 2), rkB w = 4 →
      (Finset.univ.filter fun z : WithBot (PairFace 2 2) ↦
        z ≤ w ∧ rkB z = 3 ∧ f0B z = 4).card = 3 := by decide

set_option synthInstance.maxSize 2000 in
private theorem typeD_cover :
    ∀ r r₁ r₂ : WithBot (PairFace 2 2), rkB r = 4 → rkB r₁ = 4 → rkB r₂ = 4 → r₁ ≠ r₂ →
      r₁ ≠ r → r₂ ≠ r →
      (∃ c, rkB c = 3 ∧ f0B c = 4 ∧ c ≤ r ∧ c ≤ r₁) →
      (∃ c, rkB c = 3 ∧ f0B c = 4 ∧ c ≤ r ∧ c ≤ r₂) →
      ∀ v, rkB v = 1 → v ≤ r₁ ∨ v ≤ r₂ := by decide +kernel

end Finite

namespace CombEquiv

/-- the quadrilaterals (faces of rank `3` with four vertices) of a
polytope `X` of type `D = Δ₂ × Δ₂`. (a) Every face of rank `4` contains exactly three of them.
(b) If `R, R₁, R₂` are faces of rank `4` with `R₁ ≠ R₂`, `R₁ ≠ R` and `R₂ ≠ R`, and `C₁ ≤ R, R₁`
and `C₂ ≤ R, R₂` are quadrilaterals, then every vertex of `X` lies in `R₁` or in `R₂`. -/
theorem typeD_squares (hX : PolytopeSet X)
    (hD : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) :
    (∀ R : Face X, R.rank = 4 →
      Nat.card {C : Face X // C ≤ R ∧ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} =
        3) ∧
    ∀ R R₁ R₂ C₁ C₂ : Face X, R.rank = 4 → R₁.rank = 4 → R₂.rank = 4 → R₁ ≠ R₂ → R₁ ≠ R →
      R₂ ≠ R → C₁.rank = 3 → C₂.rank = 3 → (extremePoints ℝ (C₁ : Set E)).ncard = 4 →
      (extremePoints ℝ (C₂ : Set E)).ncard = 4 → C₁ ≤ R → C₁ ≤ R₁ → C₂ ≤ R → C₂ ≤ R₂ →
      ∀ x ∈ extremePoints ℝ X, x ∈ (R₁ : Set E) ∨ x ∈ (R₂ : Set E) := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hX hD
  refine ⟨fun R hR ↦ ?_, fun R R₁ R₂ C₁ C₂ hR hR₁ hR₂ h12 h1 h2 hC₁ hC₂ hC₁4 hC₂4 hC₁R hC₁R₁
    hC₂R hC₂R₂ x hx ↦ ?_⟩
  · have := natCard_face_eq hX h (fun z a b ↦ z ≤ Θ R ∧ a = 3 ∧ b = 4)
    simp only [Θ.le_iff_le] at this
    rw [this]
    rw [rank_eq_rkB h] at hR
    exact typeD_card_squares_in_ridge _ hR
  · let W : Face X := ⟨{x}, convex_singleton _, isExtreme_singleton.2 hx⟩
    have hW : W.rank = 1 := (Face.rank_eq_one_iff hX W).2 ⟨x, hx, rfl⟩
    rw [rank_eq_rkB h] at hR hR₁ hR₂ hC₁ hC₂ hW
    rw [ncard_extremePoints_eq_f0B hX h] at hC₁4 hC₂4
    rcases typeD_cover _ _ _ hR hR₁ hR₂ (Θ.injective.ne h12) (Θ.injective.ne h1)
      (Θ.injective.ne h2) ⟨_, hC₁, hC₁4, Θ.monotone hC₁R, Θ.monotone hC₁R₁⟩
      ⟨_, hC₂, hC₂4, Θ.monotone hC₂R, Θ.monotone hC₂R₂⟩ _ hW with h' | h'
    · exact Or.inl ((Θ.le_iff_le.1 h') (mem_singleton x))
    · exact Or.inr ((Θ.le_iff_le.1 h') (mem_singleton x))

end CombEquiv

end KalaiD5
