module

public import KalaiD5.Counting.FlagFibres
public import KalaiD5.LocalGeometry.FullSign
public import KalaiD5.LocalGeometry.SegmentSplit

@[expose] public section

/-!
# One flipped sign gives a segment factor; a ridge omitting one vertex

Let `Q` be a centred centrally symmetric full-dimensional polytope with antipodal representatives
`v : ι → E`. Rank convention: a facet has rank `finrank E`, a ridge has rank `finrank E - 1`.

* `mem_coordSet_of_flipSupport_eq_singleton`: if two full facets have
  flip support `{i}` then `i ∈ J_v`, because `σ^F - σ^{F'} = 2 σ^F_i e_i` lies in `L_v`.
* `exists_faceCount_eq_three_mul_of_flipSupport_eq_singleton`: hence `s(Q) = 3 s(R)` for a slice
  `R = Q ∩ ker φ`.
* `isFullFacet_of_ridge`: if a ridge `Y ⊆ F` of a full facet `F` omits
  exactly one vertex `σ^F_k v_k` of `F`, every other facet `F'` through `Y` is full with flip
  support `{k}`, and `k ∈ J_v`.
* `exists_isFullFacet_of_ridge`: such an `F'` exists (a ridge lies in exactly two facets).
* `exists_sdiff_eq_singleton_of_card_eq_seven`: if `q = 7`, every six-vertex ridge in a full
  facet omits exactly one vertex of `F`.

Everything here is general: no reference to the dimension-five ambient space.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {Q : Set E} {v : ι → E}

namespace IsAntipodalReps

/-- A face of rank `finrank E` of a full-dimensional set `Q` is not `Q`. -/
private theorem coe_ne_of_rank_eq_finrank (hfull : FullDim Q) {F : Face Q}
    (hF : F.rank = finrank ℝ E) : (F : Set E) ≠ Q := by
  intro hFQ
  have hne : (F : Set E).Nonempty := by rw [hFQ]; exact hfull.nonempty
  rw [Face.rank_eq_finrank_vectorSpan_add_one F hne, hFQ, ← direction_affineSpan, hfull,
    AffineSubspace.direction_top, finrank_top] at hF
  omega

/-- If `s • v i` (`s = ±1`) lies in a proper face `F`, then `s` is the `i`-th sign of `F`. -/
private theorem signVec_eq_of_smul_mem (hc : CentralAt 0 Q) {F : Face Q}
    (hFQ : (F : Set E) ≠ Q) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : ι} (hm : s • v i ∈ (F : Set E)) :
    signVec v F i = s := by
  rcases hs with rfl | rfl
  · rw [signVec_of_mem (by simpa using hm)]
  · rw [signVec_of_notMem]
    intro hvi
    exact hFQ (hc.eq_of_mem_of_neg_mem F.isFaceOf hvi (by simpa using hm))

/-! ### The one flip segment corollary -/

/-- The one flip segment corollary: if two full facets `F`, `F'` of `Q` have flip support `{i}`,
then
`i ∈ J_v`, that is, `e_i ∈ L_v`. -/
theorem mem_coordSet_of_flipSupport_eq_singleton [DecidableEq ι] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {F F' : Face Q}
    (hF : IsFullFacet F) (hF' : IsFullFacet F') {i : ι}
    (hΔ : flipSupport (signVec v F) (signVec v F') = {i}) : i ∈ CubeSection.coordSet v := by
  have h1 := h.signVec_mem_rowSpace hQ hc hfull hF
  have h2 := h.signVec_mem_rowSpace hQ hc hfull hF'
  have hσ := signVec_eq_one_or_eq_neg_one v F
  have hτ := signVec_eq_one_or_eq_neg_one v F'
  have hsub : signVec v F - signVec v F' = (2 * signVec v F i) • (Pi.single i 1 : ι → ℝ) := by
    funext j
    classical
    rw [sub_apply_eq_ite_flipSupport hσ hτ j, hΔ]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hne : (2 * signVec v F i) ≠ 0 := by
    rcases hσ i with h0 | h0 <;> rw [h0] <;> norm_num
  have := Submodule.smul_mem _ (2 * signVec v F i)⁻¹ (hsub ▸ Submodule.sub_mem _ h1 h2)
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

/-- The slice count for a segment factor: if two full facets have flip support `{i}`, there is a
functional `φ` with `φ (v j) = δ_{ij}` and `s(Q) = 3 s(Q ∩ ker φ)`. -/
theorem exists_faceCount_eq_three_mul_of_flipSupport_eq_singleton [DecidableEq ι]
    [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F F' : Face Q} (hF : IsFullFacet F) (hF' : IsFullFacet F') {i : ι}
    (hΔ : flipSupport (signVec v F) (signVec v F') = {i}) :
    ∃ φ : Module.Dual ℝ E, (∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) ∧
      faceCount Q = 3 * faceCount ((LinearMap.ker φ).subtype ⁻¹' Q) := by
  obtain ⟨φ, hφ⟩ := CubeSection.mem_coordSet_iff_exists_dual.1
    (h.mem_coordSet_of_flipSupport_eq_singleton hQ hc hfull hF hF' hΔ)
  exact ⟨φ, hφ, h.faceCount_eq_three_mul hQ hc hfull hφ (by simpa using hφ i)⟩

/-! ### The ridge one flip lemma -/

/-- `s • v j = t • v k` with `s, t = ±1` forces `j = k` (injectivity and disjointness of `v`). -/
private theorem eq_of_smul_eq_smul (h : IsAntipodalReps Q v) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) {j k : ι} (hjk : s • v j = t • v k) : j = k := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact h.injective (by simpa using hjk)
  · rw [one_smul, neg_one_smul] at hjk
    exact (Set.disjoint_left.1 h.disjoint (mem_range_self j) ⟨k, by rw [hjk, neg_neg]⟩).elim
  · rw [one_smul, neg_one_smul] at hjk
    exact (Set.disjoint_left.1 h.disjoint (mem_range_self k) ⟨j, by rw [← hjk, neg_neg]⟩).elim
  · exact h.injective (by simpa using hjk)

/-- Each `s • v i` with `s = ±1` is a vertex of `Q`. -/
private theorem smul_mem_extremePoints (h : IsAntipodalReps Q v) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (i : ι) : s • v i ∈ Set.extremePoints ℝ Q := by
  rw [h.extremePoints_eq]
  rcases hs with rfl | rfl
  · exact Or.inl ⟨i, by simp⟩
  · exact Or.inr ⟨i, by simp⟩

/-- Every vertex of `Q` is `s • v i` for some `i` and `s = ±1`. -/
private theorem exists_eq_smul_of_mem_extremePoints (h : IsAntipodalReps Q v) {x : E}
    (hx : x ∈ Set.extremePoints ℝ Q) : ∃ (s : ℝ) (i : ι), (s = 1 ∨ s = -1) ∧ x = s • v i := by
  rw [h.extremePoints_eq] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ⟨1, i, Or.inl rfl, by simp⟩
  · exact ⟨-1, i, Or.inr rfl, by simp [hi]⟩

/-- The ridge one flip lemma. Let `F` be a full facet of `Q`, `Y ≤ F` a ridge (rank `d - 1`) whose
vertices are those of `F` except `σ^F_k v_k`. Then every facet `F' ≠ F` (rank `d`) through `Y` is
full, `Δ(F, F') = {k}`, and `k ∈ J_v`. The hypothesis `d ≥ 2` is not needed for this
uniqueness statement (it is needed for the existence of `F'`, `exists_isFullFacet_of_ridge`). -/
theorem isFullFacet_of_ridge [DecidableEq ι] [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    {F Y F' : Face Q} (hF : IsFullFacet F) (hYr : Y.rank + 1 = finrank ℝ E) (hYF : Y ≤ F) {k : ι}
    (hk : extremePoints ℝ (F : Set E) \ extremePoints ℝ (Y : Set E) = {signVec v F k • v k})
    (hF'r : F'.rank = finrank ℝ E) (hYF' : Y ≤ F') (hne : F' ≠ F) :
    IsFullFacet F' ∧ flipSupport (signVec v F) (signVec v F') = {k} ∧
      k ∈ CubeSection.coordSet v := by
  have hFQ' := coe_ne_of_rank_eq_finrank hfull hF'r
  have hσ : ∀ i, signVec v F i = 1 ∨ signVec v F i = -1 := signVec_eq_one_or_eq_neg_one v F
  have hYsub : (Y : Set E) ⊆ F := hYF
  have hY'sub : (Y : Set E) ⊆ F' := hYF'
  have hextF : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ Q :=
    F.isFaceOf.extremePoints_eq
  have hextY : extremePoints ℝ (Y : Set E) = (Y : Set E) ∩ extremePoints ℝ Q :=
    Y.isFaceOf.extremePoints_eq
  have hconvF : convexHull ℝ ((F : Set E) ∩ extremePoints ℝ Q) = F :=
    F.isFaceOf.convexHull_inter_extremePoints hQ
  have hconvF' : convexHull ℝ ((F' : Set E) ∩ extremePoints ℝ Q) = F' :=
    F'.isFaceOf.convexHull_inter_extremePoints hQ
  have hFQ := coe_ne_of_rank_eq_finrank hfull hF.1
  -- the vertices of `F` other than `σ^F_k v_k` lie in `Y`
  have hAY : ∀ j, j ≠ k → signVec v F j • v j ∈ (Y : Set E) := by
    intro j hj
    have hmem : signVec v F j • v j ∈ extremePoints ℝ (F : Set E) := by
      rw [hextF]
      exact ⟨h.signVec_smul_mem hF j, h.smul_mem_extremePoints (hσ j) j⟩
    by_contra hY
    have : signVec v F j • v j ∈ extremePoints ℝ (F : Set E) \ extremePoints ℝ (Y : Set E) :=
      ⟨hmem, fun hm ↦ hY (by rw [hextY] at hm; exact hm.1)⟩
    rw [hk] at this
    exact hj (h.eq_of_smul_eq_smul (hσ j) (hσ k) this)
  have hsign : ∀ j, j ≠ k → signVec v F' j = signVec v F j := fun j hj ↦
    signVec_eq_of_smul_mem hc hFQ' (hσ j) (hY'sub (hAY j hj))
  -- `σ^F_k v_k ∉ F'`, since otherwise `F ⊆ F'`
  have hkF' : signVec v F k • v k ∉ (F' : Set E) := by
    intro hkm
    have hFF' : (F : Set E) ⊆ F' := by
      rw [← hconvF]
      refine convexHull_min (fun x hx ↦ ?_) F'.isFaceOf.convex
      have hx' : x ∈ extremePoints ℝ (F : Set E) := by rw [hextF]; exact hx
      by_cases hxY : x ∈ extremePoints ℝ (Y : Set E)
      · rw [hextY] at hxY; exact hY'sub hxY.1
      · have : x ∈ ({signVec v F k • v k} : Set E) := by rw [← hk]; exact ⟨hx', hxY⟩
        rw [mem_singleton_iff.1 this]; exact hkm
    have hlt : F < F' := lt_of_le_of_ne hFF' (Ne.symm hne)
    have := Face.rank_strictMono hQ hlt
    rw [hF'r, hF.1] at this
    exact lt_irrefl _ this
  -- some vertex of `F'` is not in `Y`, and it must be `-σ^F_k v_k`
  have hw : ∃ w ∈ (F' : Set E) ∩ extremePoints ℝ Q, w ∉ (Y : Set E) := by
    by_contra hcon
    have hF'Y : (F' : Set E) ⊆ Y := by
      rw [← hconvF']
      exact convexHull_min (fun x hx ↦ by_contra fun hxY ↦ hcon ⟨x, hx, hxY⟩)
        Y.isFaceOf.convex
    have := (Face.rank_strictMono hQ).monotone (show F' ≤ Y from hF'Y)
    omega
  obtain ⟨w, ⟨hwF', hwQ⟩, hwY⟩ := hw
  obtain ⟨s, j, hs, rfl⟩ := h.exists_eq_smul_of_mem_extremePoints hwQ
  have hkneg : (-signVec v F k) • v k ∈ (F' : Set E) := by
    have hsj : s = signVec v F j ∨ s = -signVec v F j := by
      rcases hs with rfl | rfl <;> rcases hσ j with h1 | h1 <;> rw [h1] <;> simp
    by_cases hjk : j = k
    · subst hjk
      rcases hsj with rfl | rfl
      · exact (hkF' hwF').elim
      · exact hwF'
    · rcases hsj with rfl | rfl
      · exact (hwY (hAY j hjk)).elim
      · exact (hFQ' (hc.eq_of_mem_of_neg_mem F'.isFaceOf (hY'sub (hAY j hjk))
          (by simpa using hwF'))).elim
  have hsignk : signVec v F' k = -signVec v F k :=
    signVec_eq_of_smul_mem hc hFQ' (by rcases hσ k with h1 | h1 <;> rw [h1] <;> simp) hkneg
  have hall : ∀ i, signVec v F' i • v i ∈ (F' : Set E) := by
    intro i
    by_cases hik : i = k
    · subst hik; rw [hsignk]; exact hkneg
    · rw [hsign i hik]; exact hY'sub (hAY i hik)
  have hfullF' : IsFullFacet F' := by
    refine (h.isFullFacet_iff F').2 ⟨hF'r, fun i ↦ ?_⟩
    have := hall i
    rcases signVec_eq_one_or_eq_neg_one v F' i with h1 | h1 <;> rw [h1] at this
    · exact Or.inl (by simpa using this)
    · exact Or.inr (by simpa using this)
  have hΔ : flipSupport (signVec v F) (signVec v F') = {k} := by
    ext i
    rw [mem_flipSupport, mem_singleton_iff]
    by_cases hik : i = k
    · subst hik
      rw [hsignk]
      have : signVec v F i ≠ 0 := by rcases hσ i with h1 | h1 <;> rw [h1] <;> norm_num
      simp only [iff_true, ne_eq]
      intro heq
      apply this
      linarith
    · simp [hik, hsign i hik]
  exact ⟨hfullF', hΔ, h.mem_coordSet_of_flipSupport_eq_singleton hQ hc hfull hF hfullF' hΔ⟩

/-- The ridge one flip lemma, existence: under the hypotheses of `isFullFacet_of_ridge` the ridge
`Y`
lies in a second facet `F' ≠ F` (a ridge lies in exactly two facets), which is full with
`Δ(F, F') = {k}`. -/
theorem exists_isFullFacet_of_ridge [DecidableEq ι] [FiniteDimensional ℝ E]
    (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (h2 : 2 ≤ finrank ℝ E) {F Y : Face Q} (hF : IsFullFacet F) (hYr : Y.rank + 1 = finrank ℝ E)
    (hYF : Y ≤ F) {k : ι}
    (hk : extremePoints ℝ (F : Set E) \ extremePoints ℝ (Y : Set E) = {signVec v F k • v k}) :
    ∃ F' : Face Q, F' ≠ F ∧ Y ≤ F' ∧ F'.rank = finrank ℝ E ∧ IsFullFacet F' ∧
      flipSupport (signVec v F) (signVec v F') = {k} := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 2 := ⟨finrank ℝ E - 2, by omega⟩
  have hd : finrank ℝ (vectorSpan ℝ Q) = m + 2 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, hm]
  have hcard := PolytopeSet.natCard_facets_ge_ridge hQ hd Y (by omega)
  obtain ⟨a, b, hab, hset⟩ := Nat.card_eq_two_iff.1 hcard
  have hFmem : (⟨F, hYF, by rw [hF.1, hm]⟩ : {F : Face Q // Y ≤ F ∧ F.rank = m + 2}) ∈
      ({a, b} : Set _) := by rw [hset]; trivial
  have key : ∃ F' : {F : Face Q // Y ≤ F ∧ F.rank = m + 2}, F'.1 ≠ F := by
    rcases hFmem with rfl | rfl
    · exact ⟨b, fun hb ↦ hab (Subtype.ext hb.symm)⟩
    · exact ⟨a, fun ha ↦ hab (Subtype.ext ha)⟩
  obtain ⟨⟨F', hYF', hF'r⟩, hne⟩ := key
  rw [← hm] at hF'r
  obtain ⟨hfullF', hΔ, -⟩ := h.isFullFacet_of_ridge hQ hc hfull hF hYr hYF hk hF'r hYF' hne
  exact ⟨F', hne, hYF', hF'r, hfullF', hΔ⟩

/-! ### The case `q = 7` -/

/-- The vertices of a full facet `F` are the points `σ^F_i • v i`. -/
private theorem extremePoints_face_eq_range (h : IsAntipodalReps Q v) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) :
    extremePoints ℝ (F : Set E) = range fun i ↦ signVec v F i • v i := by
  have hFQ := coe_ne_of_rank_eq_finrank hfull hF.1
  have hextF : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ Q :=
    F.isFaceOf.extremePoints_eq
  rw [hextF]
  ext x
  constructor
  · rintro ⟨hxF, hxQ⟩
    obtain ⟨s, i, hs, rfl⟩ := h.exists_eq_smul_of_mem_extremePoints hxQ
    exact ⟨i, by simp only [signVec_eq_of_smul_mem hc hFQ hs hxF]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨h.signVec_smul_mem hF i, h.smul_mem_extremePoints (signVec_eq_one_or_eq_neg_one v F i) i⟩

/-- The ridge one flip lemma, the clause `q = 7`: if `Q` has seven antipodal pairs of vertices, a
face
`Y` of a full facet `F` with six vertices omits exactly one vertex of `F`, which is
`σ^F_k v_k` for some `k`. -/
theorem exists_sdiff_eq_singleton_of_card_eq_seven [Fintype ι] (h : IsAntipodalReps Q v)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hq : Fintype.card ι = 7) {F Y : Face Q}
    (hF : IsFullFacet F) (hYF : Y ≤ F) (hY6 : (extremePoints ℝ (Y : Set E)).ncard = 6) :
    ∃ k, extremePoints ℝ (F : Set E) \ extremePoints ℝ (Y : Set E) = {signVec v F k • v k} := by
  have hFr := h.extremePoints_face_eq_range hc hfull hF
  have hinj : Function.Injective fun i ↦ signVec v F i • v i := fun i j hij ↦
    h.eq_of_smul_eq_smul (signVec_eq_one_or_eq_neg_one v F i)
      (signVec_eq_one_or_eq_neg_one v F j) hij
  have hF7 : (extremePoints ℝ (F : Set E)).ncard = 7 := by
    rw [hFr, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, hq]
  have hsub : extremePoints ℝ (Y : Set E) ⊆ extremePoints ℝ (F : Set E) := by
    have hY : extremePoints ℝ (Y : Set E) = (Y : Set E) ∩ extremePoints ℝ Q :=
      Y.isFaceOf.extremePoints_eq
    have hF' : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ Q :=
      F.isFaceOf.extremePoints_eq
    rw [hY, hF']
    exact inter_subset_inter_left _ (show (Y : Set E) ⊆ F from hYF)
  have hfin : (extremePoints ℝ (F : Set E)).Finite := by rw [hFr]; exact Set.finite_range _
  have h1 : (extremePoints ℝ (F : Set E) \ extremePoints ℝ (Y : Set E)).ncard = 1 := by
    rw [Set.ncard_sdiff hsub (hfin.subset hsub), hF7, hY6]
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h1
  have hxF : x ∈ extremePoints ℝ (F : Set E) := by
    have : x ∈ extremePoints ℝ (F : Set E) \ extremePoints ℝ (Y : Set E) := by
      rw [hx]; exact mem_singleton x
    exact this.1
  rw [hFr] at hxF
  obtain ⟨k, rfl⟩ := hxF
  exact ⟨k, hx⟩

end IsAntipodalReps

end KalaiD5
