module

public import KalaiD5.LocalGeometry.PrismBelt

@[expose] public section

/-!
# The labelling `K₄ □ K₂` of three square-adjacent prisms

Setting and notation of `KalaiD5/LocalGeometry/PrismBelt.lean`: `X` is a polytope of dimension
`4`, `P 0, P 1, P 2` are triangular-prism facets meeting pairwise in squares, `S = ⋃ i, V(P i)` and
`L = ⋂ i, P i`, an edge with vertices `a₀ ≠ b₀` (part (a)).
* For each `k`, the set `σ_k = S \ V(P k)` has `8 - 6 = 2` elements (part (b)), both off `P k`; they
  are adjacent and have different neighbours on `L` (`PolytopeSet.isEdge_of_notMem_prisms`). The
  one adjacent to `a₀` is `a (k + 1)`, the one adjacent to `b₀` is `b (k + 1)`
  (`PolytopeSet.existsUnique_isEdge_of_notMem_prisms`), and `a 0 = a₀`, `b 0 = b₀`.
* `PolytopeSet.exists_labelling_iUnion_prisms`: the edges among the levels are read off with
  `PolytopeSet.isEdge_iff_exists_of_notMem_prisms` (`[x, y]` is an edge iff `x` and `y` have the
  same neighbour on `L`); injectivity of the labels follows from the edge relations, as an edge has two
  distinct vertices.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- An edge has two distinct endpoints. -/
private theorem not_isEdge_self (w : E) : ¬ IsEdge X w w :=
  fun h ↦ (isEdge_iff_isFaceOf_segment.1 h).1 rfl

private theorem fin_four_exists_ne : ∀ i j : Fin 4, ∃ m, m ≠ i ∧ m ≠ j := by
  decide

namespace PolytopeSet

/-- A vertex of the core which is not a vertex of `P k` lies off `P k`. -/
private theorem notMem_of_mem_diff {P : Fin 3 → Face X} {k : Fin 3} {w : E}
    (hw : w ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E)) :
    w ∉ (P k : Set E) := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hw.1
  have hwX : w ∈ extremePoints ℝ X := ((P m).isFaceOf.extremePoints_eq.subset hm).2
  exact fun h ↦ hw.2 ((P k).isFaceOf.extremePoints_eq.symm.subset ⟨h, hwX⟩)

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (P : Fin 3 → Face X)
  (hP : ∀ i, (P i).rank = 4 ∧
    CombEquiv ((P i : Face X) : Set E) (simplexModel 2 ×ˢ simplexModel 1))
  (hQ : ∀ i j, i ≠ j → ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
    (C : Set E) = (P i : Set E) ∩ P j)
include hX h4 hP hQ

/-- The vertical pair `σ_k = S \ V(P k)`: two adjacent vertices `u`, `v` of the core, `u` adjacent
to `a₀` and not to `b₀`, `v` adjacent to `b₀` and not to `a₀`. -/
private theorem exists_pair_diff (k : Fin 3) {a₀ b₀ : E} (hab : a₀ ≠ b₀)
    (hL : extremePoints ℝ (⋂ i, (P i : Set E)) = {a₀, b₀}) :
    ∃ u v, (⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E) = {u, v} ∧
      IsEdge X u v ∧ IsEdge X u a₀ ∧ IsEdge X v b₀ ∧ ¬ IsEdge X u b₀ ∧ ¬ IsEdge X v a₀ := by
  have hcard :
      ((⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E)).ncard = 2 := by
    rw [ncard_sdiff (subset_iUnion (fun i ↦ extremePoints ℝ (P i : Set E)) k)
        ((P k).isFaceOf.polytopeSet hX).extremePoints_finite,
      ncard_iUnion_extremePoints_prisms hX h4 P hP hQ,
      (CombEquiv.prism_faces (K := (P k : Set E)) ((P k).isFaceOf.polytopeSet hX) (hP k).2).2.1]
  obtain ⟨z, z', hzz', hσ⟩ := ncard_eq_two.1 hcard
  have hz : z ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E) := by
    rw [hσ]
    exact mem_insert z {z'}
  have hz' : z' ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E) := by
    rw [hσ]
    exact mem_insert_of_mem z rfl
  have ha₀ : a₀ ∈ extremePoints ℝ (⋂ i, (P i : Set E)) := by
    rw [hL]
    exact mem_insert a₀ {b₀}
  have hb₀ : b₀ ∈ extremePoints ℝ (⋂ i, (P i : Set E)) := by
    rw [hL]
    exact mem_insert_of_mem a₀ rfl
  have hex : ∀ w ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E),
      (IsEdge X w a₀ ∨ IsEdge X w b₀) ∧ ¬ (IsEdge X w a₀ ∧ IsEdge X w b₀) := by
    intro w hw
    have hu := existsUnique_isEdge_of_notMem_prisms hX h4 P hP hQ hw.1 (notMem_of_mem_diff hw)
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ hab (hu.unique ⟨ha₀, h1⟩ ⟨hb₀, h2⟩)⟩
    obtain ⟨c, hc, hwc⟩ := hu.exists
    rw [hL] at hc
    rcases hc with rfl | rfl
    · exact Or.inl hwc
    · exact Or.inr hwc
  obtain ⟨hE, hno⟩ := isEdge_of_notMem_prisms hX h4 P hP hQ hz.1 hz'.1 (notMem_of_mem_diff hz)
    (notMem_of_mem_diff hz') hzz'
  obtain ⟨hz1, hz2⟩ := hex z hz
  obtain ⟨hz'1, hz'2⟩ := hex z' hz'
  rcases hz1 with h1 | h1 <;> rcases hz'1 with h2 | h2
  · exact absurd ⟨h1, h2⟩ (hno a₀ ha₀.1)
  · exact ⟨z, z', hσ, hE, h1, h2, fun h ↦ hz2 ⟨h1, h⟩, fun h ↦ hz'2 ⟨h, h2⟩⟩
  · exact ⟨z', z, hσ.trans (pair_comm z z'), hE.symm, h2, h1, fun h ↦ hz'2 ⟨h2, h⟩,
      fun h ↦ hz2 ⟨h, h1⟩⟩
  · exact absurd ⟨h1, h2⟩ (hno b₀ hb₀.1)

/-- **Part (d)** (the graph `K₄ □ K₂`): the eight vertices of the core
`S = ⋃ i, V(P i)` can be labelled `a 0, …, a 3, b 0, …, b 3`, all distinct, so that
`V(P k) = S \ {a (k + 1), b (k + 1)}` (hence `a 0, b 0`, which lie in every prism, are the vertices
of the common edge `⋂ i, P i`), and two of them span an edge iff they are `a i, a j` or `b i, b j`
with `i ≠ j`, or `a i, b i`. -/
theorem exists_labelling_iUnion_prisms :
    ∃ a b : Fin 4 → E, Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
      ⋃ i, extremePoints ℝ (P i : Set E) = Set.range a ∪ Set.range b ∧
      (∀ k : Fin 3, extremePoints ℝ (P k : Set E) =
        (⋃ i, extremePoints ℝ (P i : Set E)) \ {a k.succ, b k.succ}) ∧
      (∀ i j, IsEdge X (a i) (a j) ↔ i ≠ j) ∧ (∀ i j, IsEdge X (b i) (b j) ↔ i ≠ j) ∧
      ∀ i j, IsEdge X (a i) (b j) ↔ i = j := by
  obtain ⟨L, hL2, hL⟩ := exists_edge_eq_iInter_prisms hX h4 P hP hQ
  obtain ⟨a₀, ha₀X, b₀, hb₀X, hab, hseg⟩ := (Face.rank_eq_two_iff hX L).1 hL2
  have hLe : extremePoints ℝ (⋂ i, (P i : Set E)) = {a₀, b₀} := by
    rw [← hL, hseg, extremePoints_segment]
  have hE0 : IsEdge X a₀ b₀ := ⟨L, hL2, hseg⟩
  have hL0 : a₀ ∈ ⋂ i, (P i : Set E) ∧ b₀ ∈ ⋂ i, (P i : Set E) := by
    rw [← hL, hseg]
    exact ⟨left_mem_segment ℝ a₀ b₀, right_mem_segment ℝ a₀ b₀⟩
  have hcL : ∀ c ∈ ⋂ i, (P i : Set E), c ∈ extremePoints ℝ X → c = a₀ ∨ c = b₀ := by
    intro c hc hcX
    have hcL : c ∈ (L : Set E) := by rw [hL]; exact hc
    have h : c ∈ extremePoints ℝ (L : Set E) := L.isFaceOf.extremePoints_eq.symm.subset ⟨hcL, hcX⟩
    rw [hL, hLe] at h
    exact h
  choose u v hσ huv hua hvb hub hva using fun k ↦ exists_pair_diff hX h4 P hP hQ k hab hLe
  have huS : ∀ k, u k ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E) :=
    fun k ↦ by rw [hσ k]; exact mem_insert _ _
  have hvS : ∀ k, v k ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E) :=
    fun k ↦ by rw [hσ k]; exact mem_insert_of_mem _ rfl
  have hlev : ∀ k l, k ≠ l → ∀ w w', w ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \
      extremePoints ℝ (P k : Set E) → w' ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \
      extremePoints ℝ (P l : Set E) →
      (IsEdge X w w' ↔ ∃ c ∈ ⋂ i, (P i : Set E), IsEdge X w c ∧ IsEdge X w' c) :=
    fun k l hkl w w' hw hw' ↦ isEdge_iff_exists_of_notMem_prisms hX h4 P hP hQ hw.1 hw'.1 hkl
      (notMem_of_mem_diff hw) (notMem_of_mem_diff hw')
  have huv' : ∀ k l, k ≠ l → ¬ IsEdge X (u k) (v l) := by
    intro k l hkl h
    obtain ⟨c, hc, h1, h2⟩ := (hlev k l hkl _ _ (huS k) (hvS l)).1 h
    rcases hcL c hc h1.mem_extremePoints_right with rfl | rfl
    · exact hva l h2
    · exact hub k h1
  obtain ⟨a, ha0, has⟩ : ∃ a : Fin 4 → E, a 0 = a₀ ∧ ∀ k, a k.succ = u k :=
    ⟨Fin.cons a₀ u, Fin.cons_zero _ _, Fin.cons_succ _ _⟩
  obtain ⟨b, hb0, hbs⟩ : ∃ b : Fin 4 → E, b 0 = b₀ ∧ ∀ k, b k.succ = v k :=
    ⟨Fin.cons b₀ v, Fin.cons_zero _ _, Fin.cons_succ _ _⟩
  have hAA : ∀ i j, IsEdge X (a i) (a j) ↔ i ≠ j := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [ha0] using not_isEdge_self a₀
      | succ l => simpa [ha0, has, eq_comm] using (hua l).symm
    | succ k =>
      cases j using Fin.cases with
      | zero => simpa [ha0, has] using hua k
      | succ l =>
        rw [has, has, ne_eq, Fin.succ_inj]
        by_cases hkl : k = l
        · subst hkl
          simpa using not_isEdge_self (u k)
        · exact iff_of_true (by
            exact (hlev k l hkl _ _ (huS k) (huS l)).2 ⟨a₀, hL0.1, hua k, hua l⟩) hkl
  have hBB : ∀ i j, IsEdge X (b i) (b j) ↔ i ≠ j := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [hb0] using not_isEdge_self b₀
      | succ l => simpa [hb0, hbs, eq_comm] using (hvb l).symm
    | succ k =>
      cases j using Fin.cases with
      | zero => simpa [hb0, hbs] using hvb k
      | succ l =>
        rw [hbs, hbs, ne_eq, Fin.succ_inj]
        by_cases hkl : k = l
        · subst hkl
          simpa using not_isEdge_self (v k)
        · exact iff_of_true (by
            exact (hlev k l hkl _ _ (hvS k) (hvS l)).2 ⟨b₀, hL0.2, hvb k, hvb l⟩) hkl
  have hAB : ∀ i j, IsEdge X (a i) (b j) ↔ i = j := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [ha0, hb0] using hE0
      | succ l => simpa [ha0, hbs, eq_comm] using fun h ↦ hva l h.symm
    | succ k =>
      cases j using Fin.cases with
      | zero => simpa [has, hb0] using hub k
      | succ l =>
        rw [has, hbs, Fin.succ_inj]
        by_cases hkl : k = l
        · subst hkl
          exact iff_of_true (huv k) rfl
        · exact iff_of_false (huv' k l hkl) hkl
  have hinj : ∀ c : Fin 4 → E, (∀ i j, IsEdge X (c i) (c j) ↔ i ≠ j) → Function.Injective c := by
    intro c hc i j h
    by_contra hij
    have h' := (hc i j).2 hij
    rw [h] at h'
    exact not_isEdge_self _ h'
  refine ⟨a, b, hinj a hAA, hinj b hBB, fun i j h ↦ ?_, ?_, fun k ↦ ?_, hAA, hBB, hAB⟩
  · by_cases hij : i = j
    · subst hij
      have h' := (hAB i i).2 rfl
      rw [h] at h'
      exact not_isEdge_self _ h'
    · obtain ⟨m, hmi, hmj⟩ := fin_four_exists_ne i j
      have h' := (hAA m i).2 hmi
      rw [h] at h'
      exact hmj ((hAB m j).1 h')
  · refine Subset.antisymm (fun w hw ↦ ?_) ?_
    · by_cases hwL : w ∈ ⋂ i, (P i : Set E)
      · obtain ⟨m, hm⟩ := mem_iUnion.1 hw
        rcases hcL w hwL ((P m).isFaceOf.extremePoints_eq.subset hm).2 with rfl | rfl
        · exact Or.inl ⟨0, ha0⟩
        · exact Or.inr ⟨0, hb0⟩
      · obtain ⟨k, hk⟩ := not_forall.1 fun h ↦ hwL (mem_iInter.2 h)
        have hwk : w ∈ (⋃ i, extremePoints ℝ (P i : Set E)) \ extremePoints ℝ (P k : Set E) :=
          ⟨hw, fun h ↦ hk h.1⟩
        rw [hσ k] at hwk
        rcases hwk with rfl | rfl
        · exact Or.inl ⟨k.succ, has k⟩
        · exact Or.inr ⟨k.succ, hbs k⟩
    · have h0 : ∀ c ∈ ⋂ i, (P i : Set E), c ∈ extremePoints ℝ X →
          c ∈ ⋃ i, extremePoints ℝ (P i : Set E) := fun c hc hcX ↦
        mem_iUnion.2 ⟨0, (P 0).isFaceOf.extremePoints_eq.symm.subset ⟨mem_iInter.1 hc 0, hcX⟩⟩
      rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · cases i using Fin.cases with
        | zero => exact ha0 ▸ h0 a₀ hL0.1 ha₀X
        | succ k => exact (has k).symm ▸ (huS k).1
      · cases i using Fin.cases with
        | zero => exact hb0 ▸ h0 b₀ hL0.2 hb₀X
        | succ k => exact (hbs k).symm ▸ (hvS k).1
  · rw [has, hbs, ← hσ k,
      sdiff_sdiff_cancel_left (subset_iUnion (fun i ↦ extremePoints ℝ (P i : Set E)) k)]

end PolytopeSet

end KalaiD5
