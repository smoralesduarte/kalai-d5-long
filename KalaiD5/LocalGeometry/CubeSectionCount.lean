module

public import KalaiD5.LocalGeometry.SignedFaces

@[expose] public section

/-!
# The cube-section face count

Let `v : ι → E` be antipodal representatives of a polytope `Q`. A pair `(A, B)` of index sets is
*realizable* if some functional `φ` has `φ (v i) = 1` on `A`, `φ (v i) = -1` on `B` and
`|φ (v i)| < 1` elsewhere. (The realizability predicate is kept inline; it is not a definition.)

* `IsAntipodalReps.isFaceOf_convexHull_signed_of_dual` (1): for realizable `(A, B)` the signed hull
  `conv (v '' A ∪ -(v '' B))` is a face of `Q`, namely the level set `{x ∈ Q | φ x = 1}`.
* `IsAntipodalReps.exists_signed_of_isFaceOf` (2): every nonempty proper face of `Q` is the signed
  hull of a realizable pair. Its exposing functional, scaled to maximum `1`, is the witness.
* `IsAntipodalReps.faceCount_eq_natCard_signedPairs` (3): `s(Q)` is the number of realizable pairs.
  The pair `(∅, ∅)` (witness `φ = 0`) has the empty signed hull; it is counted for `Q` itself, which
  is not a signed hull of a realizable pair (a bookkeeping swap). Every other
  realizable pair is sent to its signed hull, a nonempty proper face.

Everything here is general: an arbitrary index type, any ambient space, no dimension five.
-/

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {Q : Set E} {v : ι → E}

namespace IsAntipodalReps

/-- For a functional realizing `(A, B)`, the vertices of `Q` where it equals `1` form the signed set
`v '' A ∪ -(v '' B)`. -/
private theorem setOf_eq_signed {φ : Module.Dual ℝ E} {A B : Set ι}
    (hA : ∀ i ∈ A, φ (v i) = 1) (hB : ∀ i ∈ B, φ (v i) = -1)
    (hC : ∀ i, i ∉ A → i ∉ B → |φ (v i)| < 1) :
    {x | ∃ i, |φ (v i)| = 1 ∧ x = φ (v i) • v i} = v '' A ∪ -(v '' B) := by
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_image, mem_neg]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hiA : i ∈ A
    · exact Or.inl ⟨i, hiA, by rw [hA i hiA, one_smul]⟩
    by_cases hiB : i ∈ B
    · exact Or.inr ⟨i, hiB, by rw [hB i hiB, neg_one_smul, neg_neg]⟩
    exact absurd hi (hC i hiA hiB).ne
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, hix⟩)
    · exact ⟨i, by rw [hA i hi, abs_one], by rw [hA i hi, one_smul]⟩
    · refine ⟨i, by rw [hB i hi, abs_neg, abs_one], ?_⟩
      rw [hB i hi, neg_one_smul, hix, neg_neg]

/-- A functional realizing `(A, B)` lies in `Q°`, and its level set `{x ∈ Q | φ x = 1}` is the
signed hull `conv (v '' A ∪ -(v '' B))`. -/
private theorem level_eq_signed (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    {φ : Module.Dual ℝ E} {A B : Set ι} (hA : ∀ i ∈ A, φ (v i) = 1)
    (hB : ∀ i ∈ B, φ (v i) = -1) (hC : ∀ i, i ∉ A → i ∉ B → |φ (v i)| < 1) :
    φ ∈ polar Q ∧ {x ∈ Q | φ x = 1} = convexHull ℝ (v '' A ∪ -(v '' B)) := by
  have hpol : φ ∈ polar Q := by
    rw [h.polar_eq hQ]
    intro i
    by_cases hiA : i ∈ A
    · rw [hA i hiA, abs_one]
    by_cases hiB : i ∈ B
    · rw [hB i hiB, abs_neg, abs_one]
    exact (hC i hiA hiB).le
  exact ⟨hpol, by rw [h.level_eq_convexHull hQ hpol, setOf_eq_signed hA hB hC]⟩

/-- Part (1): if a functional `φ` equals `1` on the representatives indexed by
`A`, `-1` on those indexed by `B`, and has absolute value `< 1` on the others, then the signed hull
`conv (v '' A ∪ -(v '' B))` is a face of `Q`: it is the level set `{x ∈ Q | φ x = 1}`. For
`A = B = ∅` it is the empty face. -/
theorem isFaceOf_convexHull_signed_of_dual (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    {φ : Module.Dual ℝ E} {A B : Set ι} (hA : ∀ i ∈ A, φ (v i) = 1)
    (hB : ∀ i ∈ B, φ (v i) = -1) (hC : ∀ i, i ∉ A → i ∉ B → |φ (v i)| < 1) :
    IsFaceOf (convexHull ℝ (v '' A ∪ -(v '' B))) Q := by
  obtain ⟨hpol, hlevel⟩ := h.level_eq_signed hQ hA hB hC
  have := isFaceOf_copolarFace hQ.convex (singleton_subset_iff.2 hpol)
  simp only [copolarFace, mem_singleton_iff, forall_eq] at this
  rwa [hlevel] at this

/-- Part (2): every nonempty proper face `F` of `Q` is the signed hull
`conv (v '' A ∪ -(v '' B))` of a pair `(A, B)` realized by a functional `φ`: `φ (v i) = 1` on `A`,
`-1` on `B`, and `|φ (v i)| < 1` elsewhere. The functional is an exposing functional of `F`, scaled
so that its maximum on `Q` is `1`; the maximum is positive since `Q` is centred and `F ≠ Q`. -/
theorem exists_signed_of_isFaceOf (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) {F : Set E}
    (hF : IsFaceOf F Q) (hne : F.Nonempty) (hFQ : F ≠ Q) :
    ∃ (A B : Set ι) (φ : Module.Dual ℝ E), (∀ i ∈ A, φ (v i) = 1) ∧
      (∀ i ∈ B, φ (v i) = -1) ∧ (∀ i, i ∉ A → i ∉ B → |φ (v i)| < 1) ∧
      F = convexHull ℝ (v '' A ∪ -(v '' B)) := by
  obtain ⟨ψ, rfl⟩ := hF.exists_eq_argmax hQ hne
  obtain ⟨x₀, hx₀Q, hx₀⟩ := hne
  set M := ψ x₀ with hM
  have hcen := h.centralAt hQ
  -- `Q` is centred, so `|ψ| ≤ M` on `Q`.
  have habs : ∀ y ∈ Q, |ψ y| ≤ M := fun y hy ↦ by
    have hy' : -y ∈ Q := by
      have := hcen y hy
      rwa [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, zero_sub,
        add_zero] at this
    have := hx₀ (-y) hy'
    rw [map_neg] at this
    exact abs_le.2 ⟨by linarith, hx₀ y hy⟩
  have hMpos : 0 < M := by
    by_contra hM0
    refine hFQ (Subset.antisymm (fun x hx ↦ hx.1) fun x hx ↦ ⟨hx, fun y hy ↦ ?_⟩)
    have h1 := habs y hy
    have h2 := habs x hx
    rw [abs_le] at h1 h2
    linarith
  set φ : Module.Dual ℝ E := M⁻¹ • ψ with hφ
  have hφapp : ∀ y, φ y = M⁻¹ * ψ y := fun y ↦ by simp [hφ]
  have hφle : ∀ y ∈ Q, |φ y| ≤ 1 := fun y hy ↦ by
    rw [hφapp, abs_mul, abs_inv, abs_of_pos hMpos, inv_mul_le_iff₀ hMpos, mul_one]
    exact habs y hy
  refine ⟨{i | φ (v i) = 1}, {i | φ (v i) = -1}, φ, fun i hi ↦ hi, fun i hi ↦ hi,
    fun i hiA hiB ↦ ?_, ?_⟩
  · have hle := abs_le.1 (hφle _ (h.mem i))
    rw [mem_ofPred_eq] at hiA hiB
    exact abs_lt.2 ⟨lt_of_le_of_ne hle.1 (Ne.symm hiB), lt_of_le_of_ne hle.2 hiA⟩
  rw [← (h.level_eq_signed hQ (A := {i | φ (v i) = 1}) (B := {i | φ (v i) = -1})
    (fun _ hi ↦ hi) (fun _ hi ↦ hi) fun i hiA hiB ↦ ?_).2]
  · -- The argmax set of `ψ` is the level set `{φ = 1}`.
    ext x
    simp only [mem_ofPred_eq, hφapp]
    refine and_congr_right fun hx ↦ ⟨fun hmax ↦ ?_, fun h1 y hy ↦ ?_⟩
    · have : ψ x = M := le_antisymm (le_of_abs_le (habs x hx)) (hmax x₀ hx₀Q)
      rw [this, inv_mul_cancel₀ hMpos.ne']
    · have : ψ x = M := by field_simp at h1; linarith
      rw [this]
      exact le_of_abs_le (habs y hy)
  · have hle := abs_le.1 (hφle _ (h.mem i))
    rw [mem_ofPred_eq] at hiA hiB
    exact abs_lt.2 ⟨lt_of_le_of_ne hle.1 (Ne.symm hiB), lt_of_le_of_ne hle.2 hiA⟩

/-- Realized pairs are disjoint, since `1 ≠ -1`. -/
private theorem disjoint_of_realized {φ : Module.Dual ℝ E} {A B : Set ι}
    (hA : ∀ i ∈ A, φ (v i) = 1) (hB : ∀ i ∈ B, φ (v i) = -1) : Disjoint A B :=
  Set.disjoint_left.2 fun i hiA hiB ↦ by
    have := (hA i hiA).symm.trans (hB i hiB)
    norm_num at this

/-- For disjoint `A`, `B`, not both empty, the signed hull is not `Q`: if `i ∈ A` then the vertex
`-v i` of `Q` is not in the signed set, and if `i ∈ B` then `v i` is not. -/
private theorem convexHull_signed_ne (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    {A B : Set ι} (hAB : Disjoint A B) (hne : (A, B) ≠ (∅, ∅)) :
    convexHull ℝ (v '' A ∪ -(v '' B)) ≠ Q := by
  intro hS
  have hext := h.extremePoints_convexHull_signed hQ.convex A B
  rw [hS] at hext
  have hne' : A.Nonempty ∨ B.Nonempty := by
    by_contra hc
    simp only [not_or, not_nonempty_iff_eq_empty] at hc
    exact hne (Prod.ext hc.1 hc.2)
  rcases hne' with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hmem : -v i ∈ Set.extremePoints ℝ Q := by
      rw [h.extremePoints_eq]; exact Or.inr ⟨i, by rw [neg_neg]⟩
    rw [hext, h.neg_mem_signed_iff] at hmem
    exact Set.disjoint_left.1 hAB hi hmem
  · have hmem : v i ∈ Set.extremePoints ℝ Q := by
      rw [h.extremePoints_eq]; exact Or.inl ⟨i, rfl⟩
    rw [hext, h.mem_signed_iff] at hmem
    exact Set.disjoint_left.1 hAB hmem hi

/-- Part (3): `s(Q)` is the number of pairs `(A, B)` of index sets realized by
a functional `φ` (`φ (v i) = 1` on `A`, `-1` on `B`, `|φ (v i)| < 1` elsewhere). The pair `(∅, ∅)`,
realized by `φ = 0`, is counted for `Q` itself; every other realized pair is counted for its signed
hull `conv (v '' A ∪ -(v '' B))`, a nonempty proper face. Nonemptiness of `ι` is needed: for empty
`ι`, `Q = ∅` has no nonempty face while `(∅, ∅)` is still realized. -/
theorem faceCount_eq_natCard_signedPairs [Nonempty ι] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) :
    faceCount Q = Nat.card {AB : Set ι × Set ι // ∃ φ : Module.Dual ℝ E,
      (∀ i ∈ AB.1, φ (v i) = 1) ∧ (∀ i ∈ AB.2, φ (v i) = -1) ∧
      ∀ i, i ∉ AB.1 → i ∉ AB.2 → |φ (v i)| < 1} := by
  classical
  set R := {AB : Set ι × Set ι // ∃ φ : Module.Dual ℝ E,
      (∀ i ∈ AB.1, φ (v i) = 1) ∧ (∀ i ∈ AB.2, φ (v i) = -1) ∧
      ∀ i, i ∉ AB.1 → i ∉ AB.2 → |φ (v i)| < 1}
  have hdisj : ∀ AB : R, Disjoint AB.1.1 AB.1.2 := fun AB ↦ by
    obtain ⟨φ, hA, hB, -⟩ := AB.2
    exact disjoint_of_realized hA hB
  let S : R → Set E := fun AB ↦
    if AB.1 = (∅, ∅) then Q else convexHull ℝ (v '' AB.1.1 ∪ -(v '' AB.1.2))
  have hface : ∀ AB : R, IsFaceOf (S AB) Q := fun AB ↦ by
    simp only [S]
    split_ifs
    · exact IsFaceOf.self hQ.convex
    · obtain ⟨φ, hA, hB, hC⟩ := AB.2
      exact h.isFaceOf_convexHull_signed_of_dual hQ hA hB hC
  have hSne : ∀ AB : R, (S AB).Nonempty := fun AB ↦ by
    simp only [S]
    split_ifs with h0
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨v i, h.mem i⟩
    · refine (nonempty_iff_ne_empty.2 fun he ↦ h0 ?_).mono (subset_convexHull ℝ _)
      rw [union_empty_iff, image_eq_empty, neg_eq_empty, image_eq_empty] at he
      exact Prod.ext he.1 he.2
  let g : R → {F : Face Q // (F : Set E).Nonempty} := fun AB ↦ ⟨⟨S AB, hface AB⟩, hSne AB⟩
  have hgS : ∀ AB, ((g AB : Face Q) : Set E) = S AB := fun _ ↦ rfl
  refine (Nat.card_eq_of_bijective g ⟨fun AB AB' hg ↦ ?_, fun F ↦ ?_⟩).symm
  · have hS : S AB = S AB' := by rw [← hgS, ← hgS, hg]
    simp only [S] at hS
    split_ifs at hS with h0 h0' h0'
    · exact Subtype.ext (h0.trans h0'.symm)
    · exact absurd hS.symm (convexHull_signed_ne h hQ (hdisj AB') h0')
    · exact absurd hS (convexHull_signed_ne h hQ (hdisj AB) h0)
    · have hext := congrArg (Set.extremePoints ℝ) hS
      rw [h.extremePoints_convexHull_signed hQ.convex,
        h.extremePoints_convexHull_signed hQ.convex] at hext
      refine Subtype.ext (Prod.ext (Set.ext fun i ↦ ?_) (Set.ext fun i ↦ ?_))
      · rw [← h.mem_signed_iff (B := AB.1.2), hext, h.mem_signed_iff]
      · rw [← h.neg_mem_signed_iff (A := AB.1.1), hext, h.neg_mem_signed_iff]
  · obtain ⟨F, hFne⟩ := F
    by_cases hFQ : (F : Set E) = Q
    · refine ⟨⟨(∅, ∅), 0, by simp, by simp, by simp⟩, Subtype.ext (SetLike.coe_injective ?_)⟩
      rw [hgS, hFQ]
      simp [S]
    · obtain ⟨A, B, φ, hA, hB, hC, hFeq⟩ := h.exists_signed_of_isFaceOf hQ F.isFaceOf hFne hFQ
      replace hFeq : (F : Set E) = convexHull ℝ (v '' A ∪ -(v '' B)) := hFeq
      have h0 : (A, B) ≠ (∅, ∅) := fun h0 ↦ by
        rw [Prod.mk.injEq] at h0
        rw [h0.1, h0.2] at hFeq
        simp [hFeq] at hFne
      refine ⟨⟨(A, B), φ, hA, hB, hC⟩, Subtype.ext (SetLike.coe_injective ?_)⟩
      rw [hgS, hFeq]
      simp [S, h0]

end IsAntipodalReps

end KalaiD5
