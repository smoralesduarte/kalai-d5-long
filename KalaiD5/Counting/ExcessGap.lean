module

public import KalaiD5.Counting.FigureEdge
public import KalaiD5.Geometry.PolarFaces
public import KalaiD5.LocalGeometry.SmallSignatures

@[expose] public section

/-!
# The excess gap

For a centred centrally symmetric five-polytope `P`, the excess `x = 2 f_1(P) - 5 f_0(P)` is `0`
or at least `6`, and so is the excess `y` of `Q = polar P`. Faces are counted by rank, so
`f_0 = Nat.card {G : Face P // G.rank = 1}` and `f_1 = Nat.card {G : Face P // G.rank = 2}`; the
excesses are integers, and no subtraction in `ℕ` is used. Write `deg u` for the number of edges
through `u`.

* `PolytopeSet.exists_vertexFigure_label` (private, any dimension): the vertex figure `Y` at a
  vertex `v` (`PolytopeSet.exists_orderIso_Icc` for the faces `{v} ≤ X`) has dimension
  `dim X - 1` and `deg v` vertices. Each vertex `y` of `Y` is `Ψ [v, φ y]` for an edge `[v, φ y]`
  of `X`, the labelling `φ` is injective, `y` is simple in `Y` when `φ y` is simple in `X`
  (via `natCard_rank_ge_orderIso_Icc`), and an edge of `Y` lifts to a
  rank-`3` face of `X` containing both labels.
* `CentralAt.excess_eq_zero_or_six_le_primal`: `x = ∑_v (deg v - 5)` with nonnegative terms
  (`sum_natCard_edges_mem`, `finrank_le_natCard_edges_mem`); `deg (-v) = deg v`, `-v ≠ v`, and no
  face of rank below `6` contains `u` and `-u` (`CentralAt.eq_of_mem_of_neg_mem`), so `[v, -v]` is
  never an edge. If `0 < x < 6`, the nonsimple vertices are one antipodal pair `±v` of excess `1`
  or `2`, or two pairs `±v, ±w` of excess `1`. In the first case `Y` is a simple four-polytope
  with `6` or `7` vertices, so its charge is `0` (`two_mul_natCard_eq_iff`), against
  `ncard_extremePoints_of_charge_eq_zero`. In the second, `Y` has six vertices and its nonsimple
  vertices carry the labels `w` or `-w`; by `six_vertex_nonsimple` there are exactly two and they
  span an edge of `Y`, which lifts to a rank-`3` face of `P` through `w` and `-w`, impossible.
* `CentralAt.excess_eq_zero_or_six_le`: the primal half for `P` and for `polar P`, a centred
  centrally symmetric five-polytope in `Module.Dual ℝ E` (`polytopeSet_polar`, `fullDim_polar`,
  `centralAt_polar`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {X : Set E} {v : E}

/-- The vertex figure `Y` at a vertex `v` of a polytope `X` with `dim X ≥ 1` (so that `Y` is
nonempty), with each vertex `y` of `Y` labelled by the far endpoint `φ y` of the edge `[v, φ y]`
of `X` whose image is `{y}`: `Y` has dimension `dim X - 1` and `deg v`
vertices, the labelling is injective, `y` is simple in `Y` when `φ y` is simple in `X`, and an edge
of `Y` lifts to a rank-`3` face of `X` containing both labels. -/
private theorem exists_vertexFigure_label (hX : PolytopeSet X) (hv : v ∈ extremePoints ℝ X)
    (hd : 1 ≤ finrank ℝ (vectorSpan ℝ X)) :
    ∃ Y : Set E, PolytopeSet Y ∧
      finrank ℝ (vectorSpan ℝ Y) + 1 = finrank ℝ (vectorSpan ℝ X) ∧
      (extremePoints ℝ Y).ncard = Nat.card {G : Face X // G.rank = 2 ∧ v ∈ (G : Set E)} ∧
      ∃ φ : E → E, InjOn φ (extremePoints ℝ Y) ∧
        (∀ y ∈ extremePoints ℝ Y, IsEdge X v (φ y) ∧
          (Nat.card {G : Face X // G.rank = 2 ∧ φ y ∈ (G : Set E)} =
              finrank ℝ (vectorSpan ℝ X) →
            Nat.card {K : Face Y // K.rank = 2 ∧ y ∈ (K : Set E)} + 1 =
              finrank ℝ (vectorSpan ℝ X))) ∧
        ∀ y ∈ extremePoints ℝ Y, ∀ y' ∈ extremePoints ℝ Y, IsEdge Y y y' →
          ∃ K : Face X, K.rank = 3 ∧ φ y ∈ (K : Set E) ∧ φ y' ∈ (K : Set E) := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩
  have hvf : vf ≤ top := singleton_subset_iff.2 hv.1
  have hvfrk : vf.rank = 1 := (Face.rank_eq_one_iff hX vf).2 ⟨v, hv, rfl⟩
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hvf
  have hrk : ∀ H : Set.Icc vf top, (Ψ H).rank + 1 = (H : Face X).rank := fun H ↦ by
    rw [← hvfrk]; exact hΨ H
  -- the top of `Y` is the image of `X`, so `dim Y + 1 = dim X`
  have hdim : finrank ℝ (vectorSpan ℝ Y) + 1 = finrank ℝ (vectorSpan ℝ X) := by
    let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
    have htopY : Ψ ⟨top, hvf, le_rfl⟩ = topY := by
      refine le_antisymm (Ψ ⟨top, hvf, le_rfl⟩).isFaceOf.isExtreme.subset ?_
      have : Ψ.symm topY ≤ ⟨top, hvf, le_rfl⟩ := (Ψ.symm topY).2.2
      simpa using Ψ.monotone this
    have h1 := hrk ⟨top, hvf, le_rfl⟩
    rw [htopY] at h1
    have h2 : top.rank = finrank ℝ (vectorSpan ℝ X) + 1 :=
      Face.rank_eq_finrank_vectorSpan_add_one top ⟨v, hv.1⟩
    have hYne : Y.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      have : topY.rank = 0 := (Face.rank_eq_zero_iff topY).2 h0
      change topY.rank + 1 = top.rank at h1
      omega
    have h3 : topY.rank = finrank ℝ (vectorSpan ℝ Y) + 1 :=
      Face.rank_eq_finrank_vectorSpan_add_one topY hYne
    change topY.rank + 1 = top.rank at h1
    omega
  -- the vertices of `Y` are the edges of `X` at `v`
  have hcard : (extremePoints ℝ Y).ncard =
      Nat.card {G : Face X // G.rank = 2 ∧ v ∈ (G : Set E)} := by
    rw [← hY.natCard_rank_eq_one]
    let e₁ : {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} ≃
        {H : Set.Icc vf top // H.1.rank = 2} :=
      { toFun := fun K ↦ ⟨⟨K.1, singleton_subset_iff.2 K.2.2, K.1.isFaceOf.isExtreme.subset⟩, K.2.1⟩
        invFun := fun H ↦ ⟨H.1.1, H.2, H.1.2.1 rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine (Nat.card_congr (e₁.trans (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ ?_))).symm
    have := hrk H
    change H.1.rank = 2 ↔ (Ψ H).rank = 1
    omega
  -- the face `{y}` of `Y` for a vertex `y`, and the edge of `X` it comes from
  let yf : ∀ y ∈ extremePoints ℝ Y, Face Y := fun y hy ↦
    ⟨{y}, convex_singleton _, isExtreme_singleton.2 hy⟩
  have hyf : ∀ y (hy : y ∈ extremePoints ℝ Y), (Ψ.symm (yf y hy) : Face X).rank = 2 := by
    intro y hy
    have h1 := hrk (Ψ.symm (yf y hy))
    rw [Ψ.apply_symm_apply] at h1
    have h2 : (yf y hy).rank = 1 := (Face.rank_eq_one_iff hY _).2 ⟨y, hy, rfl⟩
    omega
  have hlab : ∀ y ∈ extremePoints ℝ Y, ∃ u, IsEdge X v u ∧ ∀ H : Set.Icc vf top,
      ((Ψ H : Face Y) : Set E) = {y} → ((H : Face X) : Set E) = segment ℝ v u := by
    intro y hy
    have key : ∀ H : Set.Icc vf top, ((Ψ H : Face Y) : Set E) = {y} → H = Ψ.symm (yf y hy) :=
      fun H h ↦ by
        rw [← Ψ.symm_apply_apply H]
        exact congrArg Ψ.symm (SetLike.coe_injective h)
    set H := Ψ.symm (yf y hy)
    obtain ⟨a, -, b, -, hab, hHab⟩ := (Face.rank_eq_two_iff hX _).1 (hyf y hy)
    have hvH : v ∈ extremePoints ℝ ((H : Face X) : Set E) := by
      have h : extremePoints ℝ ((H : Face X) : Set E) =
          ((H : Face X) : Set E) ∩ extremePoints ℝ X := (H : Face X).isFaceOf.extremePoints_eq
      rw [h]
      exact ⟨H.2.1 rfl, hv⟩
    rw [hHab, extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hvH
    rcases hvH with rfl | rfl
    · exact ⟨b, ⟨H, hyf y hy, hHab⟩, fun H' h' ↦ (key H' h') ▸ hHab⟩
    · have hHab' := hHab.trans (segment_symm ℝ a v)
      exact ⟨a, ⟨H, hyf y hy, hHab'⟩, fun H' h' ↦ (key H' h') ▸ hHab'⟩
  choose! φ hφe hφs using hlab
  have hφH : ∀ y (hy : y ∈ extremePoints ℝ Y),
      ((Ψ.symm (yf y hy) : Face X) : Set E) = segment ℝ v (φ y) := fun y hy ↦
    hφs y hy _ (by rw [Ψ.apply_symm_apply]; rfl)
  refine ⟨Y, hY, hdim, hcard, φ, fun y hy y' hy' h ↦ ?_, fun y hy ↦ ⟨hφe y hy, fun hs ↦ ?_⟩,
    fun y hy y' hy' ⟨G, hG, hGs⟩ ↦ ?_⟩
  · -- injectivity: the edges `[v, φ y]` determine the vertices `y`
    have h1 : Ψ.symm (yf y hy) = Ψ.symm (yf y' hy') :=
      Subtype.ext (SetLike.coe_injective ((hφH y hy).trans (h ▸ (hφH y' hy').symm)))
    have h2 := congrArg (fun F : Face Y ↦ (F : Set E)) (Ψ.symm.injective h1)
    exact singleton_eq_singleton_iff.1 h2
  · -- `deg y` in `Y` is the number of rank-`3` faces of `X` through `[v, φ y]`
    rw [← hX.natCard_twoFaces_supset_edge_add_one_eq (hφe y hy) hs]
    congr 1
    have h := natCard_rank_ge_orderIso_Icc Ψ hΨ (Ψ.symm (yf y hy)) 2
    rw [hvfrk, Ψ.apply_symm_apply] at h
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun K ↦ ?_))
      (h.trans (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun K ↦ ?_)))
    · change K.rank = 2 ∧ y ∈ (K : Set E) ↔ K.rank = 2 ∧ ({y} : Set E) ⊆ K
      rw [singleton_subset_iff]
    · change K.rank = 2 + 1 ∧ ((Ψ.symm (yf y hy) : Face X) : Set E) ⊆ K ∧ (K : Set E) ⊆ X ↔
        K.rank = 3 ∧ segment ℝ v (φ y) ⊆ (K : Set E)
      rw [hφH y hy]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, K.isFaceOf.isExtreme.subset⟩⟩
  · -- an edge `G` of `Y` lifts to the rank-`3` face `Ψ⁻¹ G` of `X`
    have hK := hrk (Ψ.symm G)
    rw [Ψ.apply_symm_apply, hG] at hK
    have hmem : ∀ z (hz : z ∈ extremePoints ℝ Y), z ∈ segment ℝ y y' →
        φ z ∈ ((Ψ.symm G : Face X) : Set E) := fun z hz hzs ↦ by
      have hle : Ψ.symm (yf z hz) ≤ Ψ.symm G :=
        Ψ.symm.monotone (show ({z} : Set E) ⊆ G from hGs ▸ singleton_subset_iff.2 hzs)
      have hz' : φ z ∈ ((Ψ.symm (yf z hz) : Face X) : Set E) := by
        rw [hφH z hz]; exact right_mem_segment ℝ v (φ z)
      exact hle hz'
    exact ⟨Ψ.symm G, hK.symm, hmem y hy (left_mem_segment ℝ y y'),
      hmem y' hy' (right_mem_segment ℝ y y')⟩

end PolytopeSet

/-- Splitting two distinct terms off a finite sum. -/
private theorem sum_eq_add_add_sum_erase {ι : Type*} [DecidableEq ι] {T : Finset ι} (f : ι → ℤ)
    {a b : ι}
    (ha : a ∈ T) (hb : b ∈ T) (hba : b ≠ a) :
    ∑ u ∈ T, f u = f a + f b + ∑ u ∈ (T.erase a).erase b, f u := by
  rw [← Finset.add_sum_erase T f ha,
    ← Finset.add_sum_erase (T.erase a) f (Finset.mem_erase.2 ⟨hba, hb⟩), add_assoc]

namespace CentralAt

section Primal

variable {P : Set E}

/-- `deg[X, u]` is the number of edges (faces of rank `2`) of `X` through `u`. -/
local notation "deg[" X ", " u "]" => Nat.card {G : Face X // Face.rank G = 2 ∧ u ∈ SetLike.coe G}

/-- Negation preserves vertex degrees: `deg (-u) = deg u` for a set centred at `0`. -/
private theorem natCard_edges_mem_neg (hc : CentralAt 0 P) (u : E) :
    Nat.card {G : Face P // G.rank = 2 ∧ -u ∈ (G : Set E)} =
      Nat.card {G : Face P // G.rank = 2 ∧ u ∈ (G : Set E)} := by
  refine Nat.card_congr
    { toFun := fun G ↦ ⟨⟨-(G.1 : Set E), hc.isFaceOf_neg G.1.isFaceOf⟩,
        (Face.rank_eq_of_coe_eq_neg rfl).trans G.2.1, Set.mem_neg.2 G.2.2⟩
      invFun := fun G ↦ ⟨⟨-(G.1 : Set E), hc.isFaceOf_neg G.1.isFaceOf⟩,
        (Face.rank_eq_of_coe_eq_neg rfl).trans G.2.1, Set.neg_mem_neg.2 G.2.2⟩
      left_inv := fun G ↦ Subtype.ext (SetLike.coe_injective (neg_neg (G.1 : Set E)))
      right_inv := fun G ↦ Subtype.ext (SetLike.coe_injective (neg_neg (G.1 : Set E))) }

/-- A face of a polytope centred at `0` containing `u` and `-u` is the polytope itself, of rank
`dim P + 1`. -/
private theorem rank_eq_of_mem_of_neg_mem (hP : PolytopeSet P) (hc : CentralAt 0 P) (K : Face P)
    {u : E} (hu : u ∈ (K : Set E)) (hu' : -u ∈ (K : Set E)) :
    K.rank = finrank ℝ (vectorSpan ℝ P) + 1 :=
  (Face.coe_eq_iff_rank_eq hP ⟨u, K.isFaceOf.isExtreme.subset hu⟩ K).1
    (hc.eq_of_mem_of_neg_mem K.isFaceOf hu hu')

/-- **Primal half**: for a centred centrally symmetric five-polytope `P`, the
excess `x = 2 f_1(P) - 5 f_0(P)` is `0` or at least `6`. -/
theorem excess_eq_zero_or_six_le_primal (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * (Nat.card {G : Face P // G.rank = 2} : ℤ) - 5 * Nat.card {G : Face P // G.rank = 1} = 0 ∨
      6 ≤ 2 * (Nat.card {G : Face P // G.rank = 2} : ℤ) -
        5 * Nat.card {G : Face P // G.rank = 1} := by
  classical
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  -- `x = ∑_v (deg v - 5)`
  have hx : 2 * (Nat.card {G : Face P // G.rank = 2} : ℤ) -
      5 * Nat.card {G : Face P // G.rank = 1} =
        ∑ u ∈ hP.extremePoints_finite.toFinset, ((deg[P, u] : ℤ) - 5) := by
    have h1 := hP.sum_natCard_edges_mem
    have h2 := hP.natCard_rank_eq_one
    rw [Set.ncard_eq_toFinset_card _ hP.extremePoints_finite] at h2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h2, ← Nat.cast_sum, h1]
    push_cast
    ring
  rw [hx]
  set V := hP.extremePoints_finite.toFinset with hV
  have hmemV : ∀ u, u ∈ V ↔ u ∈ extremePoints ℝ P := fun u ↦ hP.extremePoints_finite.mem_toFinset
  -- vertices have degree at least `5`, negation preserves degrees and permutes vertices
  have h5le : ∀ u ∈ V, 5 ≤ deg[P, u] := fun u hu ↦
    hd ▸ hP.finrank_le_natCard_edges_mem ((hmemV u).1 hu)
  have hnegdeg : ∀ u : E, deg[P, -u] = deg[P, u] := hc.natCard_edges_mem_neg
  have hnegV : ∀ u ∈ V, -u ∈ V := fun u hu ↦ by
    rw [hmemV, ← hc.neg_extremePoints]
    exact Set.neg_mem_neg.2 ((hmemV u).1 hu)
  -- a face containing `u` and `-u` is `P`, of rank `6`
  have hanti : ∀ (K : Face P) (u : E), u ∈ (K : Set E) → -u ∈ (K : Set E) → K.rank = 6 :=
    fun K u hu hu' ↦ by
      have := rank_eq_of_mem_of_neg_mem hP hc K hu hu'
      omega
  have hneV : ∀ u ∈ V, -u ≠ u := fun u hu h ↦ by
    let uf : Face P := ⟨{u}, convex_singleton _, isExtreme_singleton.2 ((hmemV u).1 hu)⟩
    have h1 : uf.rank = 1 := (Face.rank_eq_one_iff hP uf).2 ⟨u, (hmemV u).1 hu, rfl⟩
    have h6 := hanti uf u rfl (show -u ∈ ({u} : Set E) from h)
    omega
  have hnoedge : ∀ u, ¬ IsEdge P u (-u) := fun u ⟨G, hG, hGs⟩ ↦ by
    have := hanti G u (hGs ▸ left_mem_segment ℝ u (-u)) (hGs ▸ right_mem_segment ℝ u (-u))
    omega
  have hsumV : 0 ≤ ∑ u ∈ V, ((deg[P, u] : ℤ) - 5) :=
    Finset.sum_nonneg fun u hu ↦ by have := h5le u hu; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨hx0, hx6⟩ := hcon
  -- a nonsimple vertex `v`; then `x = 2 α_v + ∑_{u ≠ ±v} α_u`
  obtain ⟨v, hvV, hv5⟩ : ∃ v ∈ V, 5 < deg[P, v] := by
    by_contra! h
    have := Finset.sum_nonpos fun u hu ↦ (by have := h u hu; omega :
      (deg[P, u] : ℤ) - 5 ≤ 0)
    omega
  have hsplit₁ := sum_eq_add_add_sum_erase (fun u ↦ (deg[P, u] : ℤ) - 5) hvV (hnegV v hvV)
    (hneV v hvV)
  beta_reduce at hsplit₁
  have hT₁ : ∀ u, u ∈ (V.erase v).erase (-v) ↔ u ≠ -v ∧ u ≠ v ∧ u ∈ V := fun u ↦ by
    rw [Finset.mem_erase, Finset.mem_erase]
  have hsum₁ : 0 ≤ ∑ u ∈ (V.erase v).erase (-v), ((deg[P, u] : ℤ) - 5) :=
    Finset.sum_nonneg fun u hu ↦ by have := h5le u ((hT₁ u).1 hu).2.2; omega
  have hdv := hnegdeg v
  -- the vertex figure `Y` at `v`: a four-polytope with `deg v` vertices
  obtain ⟨Y, hY, hdimY, hcardY, φ, hinj, hφ, hlift⟩ :=
    hP.exists_vertexFigure_label ((hmemV v).1 hvV) (by omega)
  rw [hd] at hdimY
  simp only [hd] at hφ
  have hY4 : finrank ℝ (vectorSpan ℝ Y) = 4 := by omega
  have hφv : ∀ y ∈ extremePoints ℝ Y, φ y ∈ V ∧ φ y ≠ v ∧ φ y ≠ -v := fun y hy ↦ by
    have he := (hφ y hy).1
    exact ⟨(hmemV _).2 he.mem_extremePoints_right,
      fun h ↦ (isEdge_iff_isFaceOf_segment.1 he).1 h.symm, fun h ↦ hnoedge v (h ▸ he)⟩
  -- a vertex of `Y` whose label is simple in `P` is simple in `Y`
  have hsimple : ∀ y ∈ extremePoints ℝ Y, deg[P, φ y] = 5 → deg[Y, y] = 4 := fun y hy h ↦ by
    have := (hφ y hy).2 h
    omega
  by_cases hone : ∀ u ∈ (V.erase v).erase (-v), deg[P, u] ≤ 5
  · -- one pair `±v`: `Y` is a simple four-polytope with `6` or `7` vertices
    have hT0 := Finset.sum_nonpos fun u hu ↦ (by have := hone u hu; omega :
      (deg[P, u] : ℤ) - 5 ≤ 0)
    have hall : ∀ y ∈ extremePoints ℝ Y, deg[Y, y] = finrank ℝ (vectorSpan ℝ Y) := fun y hy ↦ by
      obtain ⟨h1, h2, h3⟩ := hφv y hy
      have := hone (φ y) ((hT₁ _).2 ⟨h3, h2, h1⟩)
      have := h5le (φ y) h1
      rw [hY4]
      exact hsimple y hy (by omega)
    have h2f := hY.two_mul_natCard_eq_iff.2 hall
    rw [hY4] at h2f
    have hu : charge Y = 0 := by
      simp only [charge]
      omega
    rcases hY.ncard_extremePoints_of_charge_eq_zero hY4 hu with h | h <;> omega
  · -- two pairs `±v, ±w`, all of excess `1`
    push Not at hone
    obtain ⟨w, hwT, hw5⟩ := hone
    obtain ⟨hwv', hwv, hwV⟩ := (hT₁ w).1 hwT
    have hw'T : -w ∈ (V.erase v).erase (-v) :=
      (hT₁ _).2 ⟨fun h ↦ hwv (neg_inj.1 h), fun h ↦ hwv' (by rw [← h, neg_neg]), hnegV w hwV⟩
    have hsplit₂ := sum_eq_add_add_sum_erase (fun u ↦ (deg[P, u] : ℤ) - 5) hwT hw'T
      (hneV w hwV)
    beta_reduce at hsplit₂
    have hT₂ : ∀ u, u ∈ (((V.erase v).erase (-v)).erase w).erase (-w) ↔
        u ≠ -w ∧ u ≠ w ∧ u ≠ -v ∧ u ≠ v ∧ u ∈ V := fun u ↦ by
      rw [Finset.mem_erase, Finset.mem_erase, hT₁]
    have hsum₂ : 0 ≤ ∑ u ∈ (((V.erase v).erase (-v)).erase w).erase (-w),
        ((deg[P, u] : ℤ) - 5) :=
      Finset.sum_nonneg fun u hu ↦ by have := h5le u ((hT₂ u).1 hu).2.2.2.2; omega
    have hdw := hnegdeg w
    -- every other vertex is simple: a third pair would give `x ≥ 6`
    have hrest : ∀ u ∈ (((V.erase v).erase (-v)).erase w).erase (-w), deg[P, u] = 5 := by
      intro u hu
      obtain ⟨hu1, hu2, hu3, hu4, huV⟩ := (hT₂ u).1 hu
      by_contra hne
      have hu5 : 5 < deg[P, u] := lt_of_le_of_ne (h5le u huV) (Ne.symm hne)
      have hu'T : -u ∈ (((V.erase v).erase (-v)).erase w).erase (-w) :=
        (hT₂ _).2 ⟨fun h ↦ hu2 (neg_inj.1 h), fun h ↦ hu1 (by rw [← h, neg_neg]),
          fun h ↦ hu4 (neg_inj.1 h), fun h ↦ hu3 (by rw [← h, neg_neg]), hnegV u huV⟩
      have hsplit₃ := sum_eq_add_add_sum_erase (fun u ↦ (deg[P, u] : ℤ) - 5) hu hu'T
        (hneV u huV)
      beta_reduce at hsplit₃
      have hsum₃ : 0 ≤ ∑ u' ∈ ((((((V.erase v).erase (-v)).erase w).erase (-w)).erase u).erase
          (-u)), ((deg[P, u'] : ℤ) - 5) :=
        Finset.sum_nonneg fun u' hu' ↦ by
          have := h5le u'
            ((hT₂ u').1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu'))).2.2.2.2
          omega
      have := hnegdeg u
      omega
    -- `Y` has six vertices, and its nonsimple vertices are labelled `w` or `-w`
    have h6 : (extremePoints ℝ Y).ncard = 6 := by omega
    obtain ⟨h2, hedge⟩ := hY.six_vertex_nonsimple hY4 h6
    have hNT : {y ∈ extremePoints ℝ Y | deg[Y, y] ≠ 4} ⊆
        {y ∈ extremePoints ℝ Y | φ y = w ∨ φ y = -w} := fun y ⟨hy, hy4⟩ ↦ ⟨hy, by
      by_contra hno
      push Not at hno
      obtain ⟨h1, h2, h3⟩ := hφv y hy
      exact hy4 (hsimple y hy (hrest _ ((hT₂ _).2 ⟨hno.2, hno.1, h3, h2, h1⟩)))⟩
    have hTfin : {y ∈ extremePoints ℝ Y | φ y = w ∨ φ y = -w}.Finite :=
      hY.extremePoints_finite.subset (sep_subset _ _)
    have hT2 : {y ∈ extremePoints ℝ Y | φ y = w ∨ φ y = -w}.ncard ≤ 2 := by
      have hpair : ({w, -w} : Set E).ncard ≤ 2 :=
        (Set.ncard_insert_le w {-w}).trans (by rw [Set.ncard_singleton])
      refine (Set.ncard_le_ncard_of_injOn φ (fun y hy ↦ ?_) (hinj.mono (sep_subset _ _))
        (toFinite _)).trans hpair
      rcases hy.2 with h | h <;> simp [h]
    have hN2 : {y ∈ extremePoints ℝ Y | deg[Y, y] ≠ 4}.ncard = 2 :=
      le_antisymm ((Set.ncard_le_ncard hNT hTfin).trans hT2) h2
    obtain ⟨a, b, hab, hNab⟩ := Set.ncard_eq_two.1 hN2
    have haN : a ∈ {y ∈ extremePoints ℝ Y | deg[Y, y] ≠ 4} := hNab ▸ mem_insert a {b}
    have hbN : b ∈ {y ∈ extremePoints ℝ Y | deg[Y, y] ≠ 4} :=
      hNab ▸ mem_insert_of_mem a rfl
    -- the edge of `Y` between them lifts to a rank-`3` face of `P` through `w` and `-w`
    obtain ⟨K, hK3, haK, hbK⟩ := hlift a haN.1 b hbN.1 (hedge a b hNab hab)
    have hφab : φ a ≠ φ b := fun h ↦ hab (hinj haN.1 hbN.1 h)
    have hneg : φ b = -φ a := by
      rcases (hNT haN).2 with h1 | h1 <;> rcases (hNT hbN).2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hφab
      · rw [h1, h2]
      · rw [h1, h2, neg_neg]
      · exact absurd (h1.trans h2.symm) hφab
    have := hanti K (φ a) haK (hneg ▸ hbK)
    omega

end Primal

variable [FiniteDimensional ℝ E] {P : Set E}

/-- For a centred centrally symmetric five-polytope `P`, the excesses
`x = 2 f_1(P) - 5 f_0(P)` and `y = 2 f_1(Q) - 5 f_0(Q)` of `P` and of `Q = polar P` are each `0`
or at least `6`. The second half is the primal half for `Q`, a centred centrally symmetric
five-polytope in `Module.Dual ℝ E`. -/
theorem excess_eq_zero_or_six_le (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    (2 * (Nat.card {G : Face P // G.rank = 2} : ℤ) - 5 * Nat.card {G : Face P // G.rank = 1} = 0 ∨
      6 ≤ 2 * (Nat.card {G : Face P // G.rank = 2} : ℤ) -
        5 * Nat.card {G : Face P // G.rank = 1}) ∧
    (2 * (Nat.card {G : Face (polar P) // G.rank = 2} : ℤ) -
          5 * Nat.card {G : Face (polar P) // G.rank = 1} = 0 ∨
      6 ≤ 2 * (Nat.card {G : Face (polar P) // G.rank = 2} : ℤ) -
          5 * Nat.card {G : Face (polar P) // G.rank = 1}) := by
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  exact ⟨hc.excess_eq_zero_or_six_le_primal hP hfull h5,
    (centralAt_polar hc).excess_eq_zero_or_six_le_primal
      (hP.polytopeSet_polar (hc.core_zero hP hfull)) hP.fullDim_polar h5'⟩

end CentralAt

end KalaiD5
