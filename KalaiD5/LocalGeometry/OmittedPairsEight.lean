module

public import KalaiD5.LocalGeometry.OmittedPairs

@[expose] public section

/-!
# Three omitted pairs force at most eight vertices

Let `X` be a polytope of dimension `4` and `V` its set of extreme points. For a facet `G` with
`|V| - 2` vertices, `V \ V(G)` is its omitted pair (`omittedPairs X`, `OmittedPairs.lean`).

* `PolytopeSet.ncard_extremePoints_le_eight_of_three_le_ncard_omittedPairs`: if there are at least
  three omitted pairs, then `|V| ≤ 8`.
* `PolytopeSet.pairwiseDisjoint_omittedPairs_of_eight`: if moreover `|V| = 8`, the omitted pairs
  are pairwise disjoint.
* `PolytopeSet.exists_square_inter_of_eight`: any two facets with `6` vertices meet in a face of
  rank `3` with `4` vertices (a square).
* `PolytopeSet.exists_edge_inter_of_eight`: any three such facets meet in a face of rank `2`
  (an edge).

The proof uses the triple-intersection bound
`PolytopeSet.ncard_extremePoints_inter_inter_le_two` of `OmittedPairs.lean` (three facets of a
four-polytope have at most two common vertices) directly: every vertex lies in `D₁ ∪ D₂ ∪ D₃` or is
common to the three facets, so `|V| ≤ |D₁ ∪ D₂ ∪ D₃| + 2 ≤ 8`. This replaces an
argument through the polygons `G₁ ∩ G₂` and fact (H1), as in the proof of the third clause of (a).
If two of the pairs meet, then `|D₁ ∪ D₂ ∪ D₃| ≤ 5` and `|V| ≤ 7`, which gives disjointness at
`|V| = 8`. For `6`-vertex facets the common vertices of two facets number `8 - 4 = 4` and those of
three number `8 - 6 = 2`; the ranks of the intersections follow from the vertex counts and the
rank bound for faces of rank at most `2`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- A face of rank at most `2` of a polytope has at most `rank` extreme points
(the counting-in-faces lemma (b), (d)). -/
private theorem ncard_extremePoints_le_rank (hX : PolytopeSet X) (K : Face X) (hK : K.rank ≤ 2) :
    (extremePoints ℝ (K : Set E)).ncard ≤ K.rank := by
  rcases (show K.rank = 0 ∨ K.rank = 1 ∨ K.rank = 2 by omega) with h | h | h
  · rw [(Face.rank_eq_zero_iff K).1 h, extremePoints_empty, ncard_empty]
    omega
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX K).1 h
    rw [hv, extremePoints_singleton, ncard_singleton]
    omega
  · obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hX K).1 h
    rw [hvw, extremePoints_segment]
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton]; omega)

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq_aux (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B := by
  by_contra hne
  exact absurd h (Face.rank_strictMono hX (lt_of_le_of_ne hAB hne)).ne

/-- The intersection of two faces of `X`, as a face. -/
private def interFace (G₁ G₂ : Face X) : Face X :=
  ⟨(G₁ : Set E) ∩ G₂, G₁.isFaceOf.inter G₂.isFaceOf⟩

private theorem coe_interFace (G₁ G₂ : Face X) :
    ((interFace G₁ G₂ : Face X) : Set E) = (G₁ : Set E) ∩ G₂ := rfl

private theorem extremePoints_interFace (G₁ G₂ : Face X) :
    extremePoints ℝ ((interFace G₁ G₂ : Face X) : Set E) =
      extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E) :=
  G₁.isFaceOf.extremePoints_inter G₂.isFaceOf

/-- The intersection of two distinct faces of the same rank has smaller rank. -/
private theorem rank_interFace_lt (hX : PolytopeSet X) {G₁ G₂ : Face X} (h : G₁.rank = G₂.rank)
    (h12 : G₁ ≠ G₂) : (interFace G₁ G₂).rank < G₁.rank := by
  have hK₁ : interFace G₁ G₂ ≤ G₁ := fun _ hx ↦ hx.1
  have hK₂ : interFace G₁ G₂ ≤ G₂ := fun _ hx ↦ hx.2
  refine Face.rank_strictMono hX (lt_of_le_of_ne hK₁ fun e ↦ h12 ?_)
  exact eq_of_le_of_rank_eq_aux hX (e ▸ hK₂) h

/-- **Three facets of a four-polytope meet in a face of rank at most `2`**: it is not a facet
(else two of the facets coincide) and not a `2`-face (a face of rank `3` lies in exactly two faces
of rank `4`, `natCard_facets_ge_ridge`). -/
private theorem rank_interFace_interFace_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {G₁ G₂ G₃ : Face X} (hG₁ : G₁.rank = 4)
    (hG₂ : G₂.rank = 4) (hG₃ : G₃.rank = 4) (h12 : G₁ ≠ G₂) (h13 : G₁ ≠ G₃) (h23 : G₂ ≠ G₃) :
    (interFace (interFace G₁ G₂) G₃).rank ≤ 2 := by
  set K := interFace (interFace G₁ G₂) G₃ with hKdef
  have hK₁ : K ≤ G₁ := fun _ hx ↦ hx.1.1
  have hK₂ : K ≤ G₂ := fun _ hx ↦ hx.1.2
  have hK₃ : K ≤ G₃ := fun _ hx ↦ hx.2
  have hle : K.rank ≤ G₁.rank := (Face.rank_strictMono hX).monotone hK₁
  have hne4 : K.rank ≠ 4 := fun h ↦ h12 <| by
    have hKG : K = G₁ := eq_of_le_of_rank_eq_aux hX hK₁ (h.trans hG₁.symm)
    exact eq_of_le_of_rank_eq_aux hX (hKG ▸ hK₂) (hG₁.trans hG₂.symm)
  have hne3 : K.rank ≠ 3 := fun h ↦ by
    have hc := hX.natCard_facets_ge_ridge (k := 2) h4 K h
    have := hX.finite_face
    have hsub : ({G₁, G₂, G₃} : Set (Face X)) ⊆ {F | K ≤ F ∧ F.rank = 2 + 2} := by
      rintro F (rfl | rfl | rfl)
      exacts [⟨hK₁, hG₁⟩, ⟨hK₂, hG₂⟩, ⟨hK₃, hG₃⟩]
    have h3 := ncard_le_ncard hsub (toFinite _)
    rw [ncard_eq_three.2 ⟨G₁, G₂, G₃, h12, h13, h23, rfl⟩, ← Nat.card_coe_set_eq] at h3
    change 3 ≤ Nat.card {F : Face X // K ≤ F ∧ F.rank = 2 + 2} at h3
    omega
  omega

/-- A face is determined by its set of extreme points, so distinct faces have distinct omitted
pairs. -/
private theorem sdiff_extremePoints_ne (hX : PolytopeSet X) {G G' : Face X} (h : G ≠ G') :
    extremePoints ℝ X \ extremePoints ℝ (G : Set E) ≠
      extremePoints ℝ X \ extremePoints ℝ (G' : Set E) := fun e ↦ h <| by
  have hs : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X :=
    G.isFaceOf.isExtreme.extremePoints_subset_extremePoints
  have hs' : extremePoints ℝ (G' : Set E) ⊆ extremePoints ℝ X :=
    G'.isFaceOf.isExtreme.extremePoints_subset_extremePoints
  have hV : extremePoints ℝ (G : Set E) = extremePoints ℝ (G' : Set E) := by
    rw [← sdiff_sdiff_cancel_left hs, ← sdiff_sdiff_cancel_left hs', e]
  exact SetLike.coe_injective
    ((G.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq (G'.isFaceOf.polytopeSet hX) hV)

/-- **Key count.** If `D₁, D₂, D₃` are three distinct omitted pairs, every vertex lies in
`D₁ ∪ D₂ ∪ D₃` or in the three facets, which have at most two common vertices; so
`n ≤ |D₁ ∪ D₂ ∪ D₃| + 2`. -/
private theorem ncard_extremePoints_le_ncard_union_add_two [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {D₁ D₂ D₃ : Set E}
    (h₁ : D₁ ∈ omittedPairs X) (h₂ : D₂ ∈ omittedPairs X) (h₃ : D₃ ∈ omittedPairs X)
    (h12 : D₁ ≠ D₂) (h13 : D₁ ≠ D₃) (h23 : D₂ ≠ D₃) :
    (extremePoints ℝ X).ncard ≤ (D₁ ∪ D₂ ∪ D₃).ncard + 2 := by
  obtain ⟨G₁, hG₁, -, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, -, rfl⟩ := h₂
  obtain ⟨G₃, hG₃, -, rfl⟩ := h₃
  have hne : ∀ {G G' : Face X}, extremePoints ℝ X \ extremePoints ℝ (G : Set E) ≠
      extremePoints ℝ X \ extremePoints ℝ (G' : Set E) → G ≠ G' := fun h e ↦ h (e ▸ rfl)
  have hle := hX.ncard_extremePoints_inter_inter_le_two h4 hG₁ hG₂ hG₃ (hne h12) (hne h13)
    (hne h23)
  set V := extremePoints ℝ X
  set T := extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E) ∩
    extremePoints ℝ (G₃ : Set E)
  set U := (V \ extremePoints ℝ (G₁ : Set E)) ∪ (V \ extremePoints ℝ (G₂ : Set E)) ∪
    (V \ extremePoints ℝ (G₃ : Set E))
  have hcover : V ⊆ U ∪ T := fun v hv ↦ by
    by_cases a₁ : v ∈ extremePoints ℝ (G₁ : Set E)
    · by_cases a₂ : v ∈ extremePoints ℝ (G₂ : Set E)
      · by_cases a₃ : v ∈ extremePoints ℝ (G₃ : Set E)
        · exact Or.inr ⟨⟨a₁, a₂⟩, a₃⟩
        · exact Or.inl (Or.inr ⟨hv, a₃⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hv, a₂⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hv, a₁⟩))
  have hUV : U ∪ T ⊆ V :=
    union_subset (union_subset (union_subset sdiff_subset sdiff_subset) sdiff_subset)
      (inter_subset_left.trans (inter_subset_left.trans
        G₁.isFaceOf.isExtreme.extremePoints_subset_extremePoints))
  have hc := ncard_le_ncard hcover (hX.extremePoints_finite.subset hUV)
  have hu := ncard_union_le U T
  omega

/-- **Part (c), first clause**: if there are at least three omitted pairs, the
polytope has at most eight vertices. Three distinct omitted pairs `D₁, D₂, D₃` have
`|D₁ ∪ D₂ ∪ D₃| ≤ 6`, and `n ≤ |D₁ ∪ D₂ ∪ D₃| + 2`. -/
theorem ncard_extremePoints_le_eight_of_three_le_ncard_omittedPairs [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h3 : 3 ≤ (omittedPairs X).ncard) : (extremePoints ℝ X).ncard ≤ 8 := by
  by_contra hn
  push Not at hn
  have hfin : (omittedPairs X).Finite := finite_of_ncard_ne_zero (by omega)
  obtain ⟨D₁, D₂, D₃, h₁, h₂, h₃, h12, h13, h23⟩ := (two_lt_ncard_iff hfin).1 (by omega)
  have hkey := hX.ncard_extremePoints_le_ncard_union_add_two h4 h₁ h₂ h₃ h12 h13 h23
  have hs := fun D (hD : D ∈ omittedPairs X) ↦
    hX.subset_and_ncard_of_mem_omittedPairs h4 (by omega) hD
  have hu₁ := ncard_union_le (D₁ ∪ D₂) D₃
  have hu₂ := ncard_union_le D₁ D₂
  have := (hs D₁ h₁).2
  have := (hs D₂ h₂).2
  have := (hs D₃ h₃).2
  omega

/-- **Part (c), second clause**: at eight vertices, with at least three omitted
pairs, the omitted pairs are pairwise disjoint. If `D₁` met `D₂`, then for a third omitted pair
`D₃` we would have `|D₁ ∪ D₂ ∪ D₃| ≤ 3 + 2 = 5`, so `8 ≤ 5 + 2`. -/
theorem pairwiseDisjoint_omittedPairs_of_eight [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (h3 : 3 ≤ (omittedPairs X).ncard) : (omittedPairs X).PairwiseDisjoint id := by
  intro D₁ h₁ D₂ h₂ h12
  have hfin : (omittedPairs X).Finite := finite_of_ncard_ne_zero (by omega)
  have hs := fun D (hD : D ∈ omittedPairs X) ↦
    hX.subset_and_ncard_of_mem_omittedPairs h4 (by omega) hD
  obtain ⟨D₃, h₃, h13, h23⟩ : ∃ D₃ ∈ omittedPairs X, D₃ ≠ D₁ ∧ D₃ ≠ D₂ := by
    have hsub : ({D₁, D₂} : Set (Set E)) ⊆ omittedPairs X :=
      insert_subset h₁ (singleton_subset_iff.2 h₂)
    have := ncard_sdiff hsub
    have h2 := ncard_pair h12
    obtain ⟨D₃, hD₃⟩ := nonempty_of_ncard_ne_zero (s := omittedPairs X \ {D₁, D₂}) (by omega)
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hD₃
    exact ⟨D₃, hD₃.1, hD₃.2.1, hD₃.2.2⟩
  show Disjoint D₁ D₂
  by_contra hd
  have hm : (D₁ ∩ D₂).Nonempty := not_disjoint_iff_nonempty_inter.1 hd
  have hkey := hX.ncard_extremePoints_le_ncard_union_add_two h4 h₁ h₂ h₃ h12 h13.symm h23.symm
  have hf₁ : D₁.Finite := finite_of_ncard_ne_zero (by rw [(hs D₁ h₁).2]; omega)
  have hpos : 0 < (D₁ ∩ D₂).ncard := (ncard_pos (hf₁.subset inter_subset_left)).2 hm
  have hu₁ := ncard_union_le (D₁ ∪ D₂) D₃
  have hu₂ := ncard_union_add_ncard_inter D₁ D₂ hf₁ (finite_of_ncard_ne_zero
    (by rw [(hs D₂ h₂).2]; omega))
  have := (hs D₁ h₁).2
  have := (hs D₂ h₂).2
  have := (hs D₃ h₃).2
  omega

/-- A facet with `6` vertices of an eight-vertex polytope has an omitted pair. -/
private theorem mem_omittedPairs_of_six {G : Face X} (h8 : (extremePoints ℝ X).ncard = 8)
    (hG : G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 6) :
    extremePoints ℝ X \ extremePoints ℝ (G : Set E) ∈ omittedPairs X :=
  ⟨G, hG.1, by omega, rfl⟩

/-- The omitted pairs of two distinct `6`-vertex facets of an eight-vertex polytope with at least
three omitted pairs are disjoint. -/
private theorem disjoint_sdiff_of_eight [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (h3 : 3 ≤ (omittedPairs X).ncard) {G₁ G₂ : Face X}
    (hG₁ : G₁.rank = 4 ∧ (extremePoints ℝ (G₁ : Set E)).ncard = 6)
    (hG₂ : G₂.rank = 4 ∧ (extremePoints ℝ (G₂ : Set E)).ncard = 6) (h12 : G₁ ≠ G₂) :
    Disjoint (extremePoints ℝ X \ extremePoints ℝ (G₁ : Set E))
      (extremePoints ℝ X \ extremePoints ℝ (G₂ : Set E)) :=
  hX.pairwiseDisjoint_omittedPairs_of_eight h4 h8 h3 (mem_omittedPairs_of_six h8 hG₁)
    (mem_omittedPairs_of_six h8 hG₂) (sdiff_extremePoints_ne hX h12)

/-- Two distinct `6`-vertex facets have `4` common vertices. -/
private theorem ncard_inter_extremePoints_eq_four [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (h3 : 3 ≤ (omittedPairs X).ncard) {G₁ G₂ : Face X}
    (hG₁ : G₁.rank = 4 ∧ (extremePoints ℝ (G₁ : Set E)).ncard = 6)
    (hG₂ : G₂.rank = 4 ∧ (extremePoints ℝ (G₂ : Set E)).ncard = 6) (h12 : G₁ ≠ G₂) :
    (extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E)).ncard = 4 := by
  have hd := hX.disjoint_sdiff_of_eight h4 h8 h3 hG₁ hG₂ h12
  have hs₁ : extremePoints ℝ (G₁ : Set E) ⊆ extremePoints ℝ X :=
    G₁.isFaceOf.isExtreme.extremePoints_subset_extremePoints
  have hs₂ : extremePoints ℝ (G₂ : Set E) ⊆ extremePoints ℝ X :=
    G₂.isFaceOf.isExtreme.extremePoints_subset_extremePoints
  set V := extremePoints ℝ X
  have hD₂ : V \ extremePoints ℝ (G₂ : Set E) ⊆ extremePoints ℝ (G₁ : Set E) := fun x hx ↦ by
    by_contra h
    exact disjoint_left.1 hd ⟨hx.1, h⟩ hx
  have hcard : (V \ extremePoints ℝ (G₂ : Set E)).ncard = 2 := by
    rw [ncard_sdiff hs₂ ((G₂.isFaceOf.polytopeSet hX).extremePoints_finite)]
    omega
  have heq : extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E) =
      extremePoints ℝ (G₁ : Set E) \ (V \ extremePoints ℝ (G₂ : Set E)) := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, fun h' ↦ h'.2 h.2⟩,
      fun h ↦ ⟨h.1, by_contra fun h' ↦ h.2 ⟨hs₁ h.1, h'⟩⟩⟩
  have hfin : (V \ extremePoints ℝ (G₂ : Set E)).Finite :=
    hX.extremePoints_finite.subset sdiff_subset
  rw [heq, ncard_sdiff hD₂ hfin, hG₁.2, hcard]

/-- Three distinct `6`-vertex facets have `2` common vertices. -/
private theorem ncard_inter_inter_extremePoints_eq_two [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h8 : (extremePoints ℝ X).ncard = 8) (h3 : 3 ≤ (omittedPairs X).ncard) {G₁ G₂ G₃ : Face X}
    (hG₁ : G₁.rank = 4 ∧ (extremePoints ℝ (G₁ : Set E)).ncard = 6)
    (hG₂ : G₂.rank = 4 ∧ (extremePoints ℝ (G₂ : Set E)).ncard = 6)
    (hG₃ : G₃.rank = 4 ∧ (extremePoints ℝ (G₃ : Set E)).ncard = 6)
    (h12 : G₁ ≠ G₂) (h13 : G₁ ≠ G₃) (h23 : G₂ ≠ G₃) :
    (extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E) ∩
      extremePoints ℝ (G₃ : Set E)).ncard = 2 := by
  have hd₁ := hX.disjoint_sdiff_of_eight h4 h8 h3 hG₁ hG₃ h13
  have hd₂ := hX.disjoint_sdiff_of_eight h4 h8 h3 hG₂ hG₃ h23
  have hs₁ : extremePoints ℝ (G₁ : Set E) ⊆ extremePoints ℝ X :=
    G₁.isFaceOf.isExtreme.extremePoints_subset_extremePoints
  have hs₃ : extremePoints ℝ (G₃ : Set E) ⊆ extremePoints ℝ X :=
    G₃.isFaceOf.isExtreme.extremePoints_subset_extremePoints
  have h42 := hX.ncard_inter_extremePoints_eq_four h4 h8 h3 hG₁ hG₂ h12
  set V := extremePoints ℝ X
  have hD₃ : V \ extremePoints ℝ (G₃ : Set E) ⊆
      extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E) := fun x hx ↦
    ⟨by_contra fun h ↦ disjoint_left.1 hd₁ ⟨hx.1, h⟩ hx,
      by_contra fun h ↦ disjoint_left.1 hd₂ ⟨hx.1, h⟩ hx⟩
  have hcard : (V \ extremePoints ℝ (G₃ : Set E)).ncard = 2 := by
    rw [ncard_sdiff hs₃ ((G₃.isFaceOf.polytopeSet hX).extremePoints_finite)]
    omega
  have heq : extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E) ∩
      extremePoints ℝ (G₃ : Set E) = (extremePoints ℝ (G₁ : Set E) ∩
        extremePoints ℝ (G₂ : Set E)) \ (V \ extremePoints ℝ (G₃ : Set E)) := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, fun h' ↦ h'.2 h.2⟩,
      fun h ↦ ⟨h.1, by_contra fun h' ↦ h.2 ⟨hs₁ h.1.1, h'⟩⟩⟩
  have hfin : (V \ extremePoints ℝ (G₃ : Set E)).Finite :=
    hX.extremePoints_finite.subset sdiff_subset
  rw [heq, ncard_sdiff hD₃ hfin, h42, hcard]

/-- **Part (c), third clause**: at eight vertices, with at least three omitted
pairs, two facets with `6` vertices meet in a square: a face of rank `3` with `4` vertices. Their
intersection is a face below `G₁`, not `G₁` itself, so of rank at most `3`; it has `8 - 4 = 4`
vertices, so its rank is not at most `2`. -/
theorem exists_square_inter_of_eight [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (h3 : 3 ≤ (omittedPairs X).ncard) {G1 G2 : Face X}
    (hG1 : G1.rank = 4 ∧ (extremePoints ℝ (G1 : Set E)).ncard = 6)
    (hG2 : G2.rank = 4 ∧ (extremePoints ℝ (G2 : Set E)).ncard = 6) (h12 : G1 ≠ G2) :
    ∃ K : Face X, K.rank = 3 ∧ (K : Set E) = (G1 : Set E) ∩ (G2 : Set E) ∧
      (extremePoints ℝ (K : Set E)).ncard = 4 := by
  have hV : (extremePoints ℝ ((interFace G1 G2 : Face X) : Set E)).ncard = 4 := by
    rw [extremePoints_interFace]
    exact hX.ncard_inter_extremePoints_eq_four h4 h8 h3 hG1 hG2 h12
  have hlt := rank_interFace_lt hX (hG1.1.trans hG2.1.symm) h12
  refine ⟨interFace G1 G2, ?_, rfl, hV⟩
  by_contra hne
  have h2 : (interFace G1 G2).rank ≤ 2 := by omega
  have := ncard_extremePoints_le_rank hX _ h2
  omega

/-- **Part (c), fourth clause**: at eight vertices, with at least three omitted
pairs, three distinct facets with `6` vertices meet in an edge: a face of rank `2`. Their
intersection has rank at most `2` (three facets of a four-polytope) and `8 - 6 = 2` vertices, so its
rank is not at most `1`. -/
theorem exists_edge_inter_of_eight [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (h3 : 3 ≤ (omittedPairs X).ncard) {G1 G2 G3 : Face X}
    (hG1 : G1.rank = 4 ∧ (extremePoints ℝ (G1 : Set E)).ncard = 6)
    (hG2 : G2.rank = 4 ∧ (extremePoints ℝ (G2 : Set E)).ncard = 6)
    (hG3 : G3.rank = 4 ∧ (extremePoints ℝ (G3 : Set E)).ncard = 6)
    (h12 : G1 ≠ G2) (h13 : G1 ≠ G3) (h23 : G2 ≠ G3) :
    ∃ K : Face X, K.rank = 2 ∧ (K : Set E) = (G1 : Set E) ∩ (G2 : Set E) ∩ (G3 : Set E) := by
  have hV : (extremePoints ℝ ((interFace (interFace G1 G2) G3 : Face X) : Set E)).ncard = 2 := by
    rw [extremePoints_interFace, extremePoints_interFace]
    exact hX.ncard_inter_inter_extremePoints_eq_two h4 h8 h3 hG1 hG2 hG3 h12 h13 h23
  have hle := rank_interFace_interFace_le_two hX h4 hG1.1 hG2.1 hG3.1 h12 h13 h23
  refine ⟨interFace (interFace G1 G2) G3, ?_, rfl⟩
  by_contra hne
  have h1 : (interFace (interFace G1 G2) G3).rank ≤ 1 := by omega
  have := ncard_extremePoints_le_rank hX _ (h1.trans (by norm_num))
  omega

end PolytopeSet

end KalaiD5
