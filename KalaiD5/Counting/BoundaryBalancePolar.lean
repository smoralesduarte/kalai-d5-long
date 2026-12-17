module

public import KalaiD5.Counting.BoundaryBalance
public import KalaiD5.Counting.FlagTransport
public import KalaiD5.Counting.RidgeMoments
public import KalaiD5.Counting.Slack

@[expose] public section

/-!
# Boundary balance of a three-polytope, second part

For a three-polytope `X` put `α = f_0 - 4`, `β = f_2 - 4`, `σ_x = deg x - 3` and `λ_C = f_0(C) - 3`,
all in `ℤ`, where `deg x` is the number of faces of rank `2` through `x` and `f_2` the number of
faces of rank `3`.

* `PolytopeSet.finsum_natCard_edges_mem_sub_three_eq`: `∑_x σ_x = 2 β - α`, from the degree sum
  `sum_natCard_edges_mem` and `ridgeMoment_eq_of_finrank_eq_three`.
* `PolytopeSet.natCard_edges_mem_sub_three_add_finsum_le`: the polar inequality
  `σ_x + ∑_{C ∋ x} λ_C ≤ α`.
* `PolytopeSet.natCard_edges_mem_sub_three_add_le`: `σ_x + λ_C ≤ min (α, β)` at an incident
  vertex-facet pair.

The sum `∑_C λ_C = 2 α - β` is `twoFaceExcess_eq_of_finrank_eq_three`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **`∑_x σ_x = 2 β - α`**: for a three-polytope `X`, the degree excesses
`deg x - 3` over the vertices add up to `2 (f_2 - 4) - (f_0 - 4)`. This is the degree sum
`∑_x deg x = 2 f_1` (`sum_natCard_edges_mem`) together with
`2 (f_2 - 4) - (f_0 - 4) = 2 f_1 - 3 f_0` (`ridgeMoment_eq_of_finrank_eq_three`). -/
theorem finsum_natCard_edges_mem_sub_three_eq (hX : PolytopeSet X)
    (h3 : finrank ℝ (vectorSpan ℝ X) = 3) :
    ∑ᶠ x ∈ extremePoints ℝ X,
        ((Nat.card {G : Face X // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3) =
      2 * ((Nat.card {G : Face X // G.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ X).ncard : ℤ) - 4) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hX.extremePoints_finite, Finset.sum_sub_distrib,
    Finset.sum_const, Set.ncard_eq_toFinset_card _ hX.extremePoints_finite]
  have h := hX.sum_natCard_edges_mem
  have h' : ∑ v ∈ hX.extremePoints_finite.toFinset,
      (Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} : ℤ) =
        2 * (Nat.card {K : Face X // K.rank = 2} : ℤ) := by exact_mod_cast h
  have hr := hX.ridgeMoment_eq_of_finrank_eq_three h3
  rw [Set.ncard_eq_toFinset_card _ hX.extremePoints_finite] at hr
  rw [h', nsmul_eq_mul]
  linarith

/-! ### The polar inequality with core point `0` -/

section Core

variable [FiniteDimensional ℝ E]

/-- The polar inequality for a three-polytope `Y` with core point `0`: the polar `Y°` has the
facet `x^◇` dual to the vertex `x`, with `deg x` vertices; `natCard_rank_three_sub_four_eq` for `Y°`
and this facet, with `η ≥ 0`, is the inequality. -/
private theorem polar_inequality_core {Y : Set E} (hY : PolytopeSet Y) (h3 : finrank ℝ E = 3)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ Y) {x : E} (hx : x ∈ extremePoints ℝ Y) :
    ((Nat.card {G : Face Y // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3) +
        ∑ᶠ C : {C : Face Y // C.rank = 3 ∧ x ∈ (C : Set E)},
          (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) ≤
      ((extremePoints ℝ Y).ncard : ℤ) - 4 := by
  classical
  have hQ : PolytopeSet (polar Y) := hY.polytopeSet_polar h0
  have hQ3 : finrank ℝ (vectorSpan ℝ (polar Y)) = 3 := by
    rw [vectorSpan_eq_top_of_core hY.core_polar, finrank_top, Subspace.dual_finrank_eq, h3]
  set Φ := polarFaceEquiv hY h0
  have hr : ∀ A : Face Y, A.rank + (OrderDual.ofDual (Φ A)).rank = 4 := fun A ↦ by
    have := rank_add_rank_polarFaceEquiv hY h0 A
    rwa [h3] at this
  let Gx : Face Y := Face.ofExtremePoint hx
  have hGx : Gx.rank = 1 := Face.rank_ofExtremePoint hx
  obtain ⟨F, hFdef⟩ : ∃ F : Face (polar Y), F = OrderDual.ofDual (Φ Gx) := ⟨_, rfl⟩
  have hF : F.rank = 3 := by
    have := hr Gx
    rw [← hFdef] at this
    omega
  have key := hQ.natCard_rank_three_sub_four_eq hQ3 F hF
  have hη := hQ.ncard_extremePoints_diff_le_natCard_add_one F
  have hη' : (((extremePoints ℝ (polar Y)) \ (F : Set (Module.Dual ℝ E))).ncard : ℤ) ≤
      (Nat.card {G : Face (polar Y) // G.rank = 2 ∧
        Disjoint (G : Set (Module.Dual ℝ E)) (F : Set (Module.Dual ℝ E))} : ℤ) + 1 := by
    exact_mod_cast hη
  -- (a) the facets of `Y°` are as many as the vertices of `Y`
  have ha : Nat.card {G : Face (polar Y) // G.rank = 3} = (extremePoints ℝ Y).ncard := by
    rw [natCard_rank_polar hY h0 (j := 1) (k := 3) (by omega), hY.natCard_rank_eq_one]
  -- (b) the facet `F` has `deg x` vertices
  have hb : (extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard =
      Nat.card {G : Face Y // G.rank = 2 ∧ x ∈ (G : Set E)} := by
    rw [hQ.ncard_extremePoints_eq_natCard_edges hF]
    have e2 := natCard_le_polarFaceEquiv hY h0 Gx (j := 2) (k := 2) (by rw [h3])
    rw [← hFdef] at e2
    exact e2.trans (Nat.card_congr (Equiv.subtypeEquivRight fun K ↦
      and_comm.trans (and_congr_right fun _ ↦ Set.singleton_subset_iff)))
  -- (c) the vertices of `F` are dual to the facets through `x`
  have hc : ∑ᶠ y ∈ extremePoints ℝ (F : Set (Module.Dual ℝ E)),
      ((Nat.card {G : Face (polar Y) // G.rank = 2 ∧ y ∈ (G : Set (Module.Dual ℝ E))} : ℤ) - 3) =
        ∑ᶠ C : {C : Face Y // C.rank = 3 ∧ x ∈ (C : Set E)},
          (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) := by
    have hFQ : ∀ y ∈ extremePoints ℝ (F : Set (Module.Dual ℝ E)),
        y ∈ extremePoints ℝ (polar Y) := fun y hy ↦ by
      have := F.isFaceOf.extremePoints_eq (P := polar Y)
      exact (this ▸ hy).2
    have hjrank : ∀ (y : Module.Dual ℝ E)
        (hy : y ∈ extremePoints ℝ (F : Set (Module.Dual ℝ E))),
        (Φ.symm (OrderDual.toDual (Face.ofExtremePoint (hFQ y hy)))).rank = 3 := fun y hy ↦ by
      have := hr (Φ.symm (OrderDual.toDual (Face.ofExtremePoint (hFQ y hy))))
      rw [OrderIso.apply_symm_apply, OrderDual.ofDual_toDual,
        Face.rank_ofExtremePoint (hFQ y hy)] at this
      omega
    have hjle : ∀ (y : Module.Dual ℝ E)
        (hy : y ∈ extremePoints ℝ (F : Set (Module.Dual ℝ E))),
        Gx ≤ Φ.symm (OrderDual.toDual (Face.ofExtremePoint (hFQ y hy))) := fun y hy ↦ by
      rw [← Φ.le_iff_le, OrderIso.apply_symm_apply]
      show Face.ofExtremePoint (hFQ y hy) ≤ OrderDual.ofDual (Φ Gx)
      rw [← hFdef]
      exact Set.singleton_subset_iff.2 hy.1
    have hdegj : ∀ (y : Module.Dual ℝ E)
        (hy : y ∈ extremePoints ℝ (F : Set (Module.Dual ℝ E))),
        Nat.card {G : Face (polar Y) // G.rank = 2 ∧ y ∈ (G : Set (Module.Dual ℝ E))} =
          (extremePoints ℝ
            ((Φ.symm (OrderDual.toDual (Face.ofExtremePoint (hFQ y hy))) : Face Y) : Set E)).ncard :=
      fun y hy ↦ by
      rw [hY.ncard_extremePoints_eq_natCard_edges (hjrank y hy)]
      have e2 := natCard_polarFaceEquiv_le hY h0
        (Φ.symm (OrderDual.toDual (Face.ofExtremePoint (hFQ y hy)))) (j := 2) (k := 2) (by rw [h3])
      rw [OrderIso.apply_symm_apply, OrderDual.ofDual_toDual] at e2
      refine Eq.trans ?_ e2
      exact Nat.card_congr (Equiv.subtypeEquivRight fun K ↦
        and_comm.trans (and_congr_left fun _ ↦ (Set.singleton_subset_iff (a := y)).symm))
    let j : extremePoints ℝ (F : Set (Module.Dual ℝ E)) →
        {C : Face Y // C.rank = 3 ∧ x ∈ (C : Set E)} := fun y ↦
      ⟨Φ.symm (OrderDual.toDual (Face.ofExtremePoint (hFQ y.1 y.2))), hjrank y.1 y.2,
        hjle y.1 y.2 (Set.mem_singleton x)⟩
    have hj : Function.Bijective j := by
      refine ⟨fun y y' h ↦ ?_, fun ⟨L, hL3, hxL⟩ ↦ ?_⟩
      · have h1 := Φ.symm.injective (congrArg Subtype.val h)
        have h2 := congrArg (fun K : Face (polar Y) ↦ (K : Set (Module.Dual ℝ E)))
          (OrderDual.toDual.injective h1)
        exact Subtype.ext (Set.singleton_eq_singleton_iff.1 h2)
      · set w : Face (polar Y) := OrderDual.ofDual (Φ L) with hw
        have hw1 : w.rank = 1 := by
          have : L.rank + w.rank = 4 := hr L
          omega
        obtain ⟨y, hy, hwy⟩ := (Face.rank_eq_one_iff hQ w).1 hw1
        have hLF : w ≤ F := by
          rw [hFdef]
          exact Φ.le_iff_le.2 (show Gx ≤ L from Set.singleton_subset_iff.2 hxL)
        have hyF : y ∈ extremePoints ℝ (F : Set (Module.Dual ℝ E)) := by
          have hext : extremePoints ℝ (F : Set (Module.Dual ℝ E)) =
              (F : Set (Module.Dual ℝ E)) ∩ extremePoints ℝ (polar Y) :=
            F.isFaceOf.extremePoints_eq
          rw [hext]
          exact ⟨hLF (show y ∈ (w : Set (Module.Dual ℝ E)) by rw [hwy]; exact rfl), hy⟩
        refine ⟨⟨y, hyF⟩, Subtype.ext ?_⟩
        change Φ.symm (OrderDual.toDual (Face.ofExtremePoint (hFQ y hyF))) = L
        rw [OrderIso.symm_apply_eq]
        exact congrArg OrderDual.toDual (SetLike.coe_injective hwy.symm)
    rw [← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv (Equiv.ofBijective j hj)]
    exact finsum_congr fun y ↦ by
      rw [hdegj y.1 y.2]
      rfl
  rw [ha, hb, hc] at key
  linarith

end Core

/-! ### Transport along injective affine maps -/

section Transport

variable {E' : Type*} [AddCommGroup E'] [Module ℝ E']

/-- The order isomorphism `Face Y ≃o Face (φ '' Y)`, `F ↦ φ '' F`, for an injective affine map. -/
private def faceImage (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (Y : Set E') :
    Face Y ≃o Face (φ '' Y) where
  toFun F := ⟨φ '' (F : Set E'), (isFaceOf_image_iff_of_injective φ hφ).2 F.isFaceOf⟩
  invFun G := ⟨φ ⁻¹' (G : Set E), (IsFaceOf.preimage_of_injective φ hφ G.isFaceOf).1⟩
  left_inv F := SetLike.coe_injective (hφ.preimage_image _)
  right_inv G := SetLike.coe_injective (IsFaceOf.preimage_of_injective φ hφ G.isFaceOf).2
  map_rel_iff' := by
    intro F G
    change φ '' (F : Set E') ⊆ φ '' (G : Set E') ↔ (F : Set E') ⊆ G
    exact image_subset_image_iff hφ

private theorem rank_faceImage (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (Y : Set E')
    (F : Face Y) : (faceImage φ hφ Y F).rank = F.rank :=
  Face.rank_image_of_injective φ hφ F _

/-- The three quantities of the polar inequality are unchanged by an injective affine map. -/
private theorem natCard_edges_mem_image (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (Y : Set E')
    (y : E') :
    Nat.card {G : Face (φ '' Y) // G.rank = 2 ∧ φ y ∈ (G : Set E)} =
      Nat.card {G : Face Y // G.rank = 2 ∧ y ∈ (G : Set E')} :=
  (Nat.card_congr ((faceImage φ hφ Y).toEquiv.subtypeEquiv fun G ↦ by
    change G.rank = 2 ∧ y ∈ (G : Set E') ↔
      (faceImage φ hφ Y G).rank = 2 ∧ φ y ∈ φ '' (G : Set E')
    rw [rank_faceImage, hφ.mem_set_image])).symm

private theorem finsum_ncard_image (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (Y : Set E')
    (y : E') :
    ∑ᶠ C : {C : Face (φ '' Y) // C.rank = 3 ∧ φ y ∈ (C : Set E)},
        (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) =
      ∑ᶠ C : {C : Face Y // C.rank = 3 ∧ y ∈ (C : Set E')},
        (((extremePoints ℝ (C : Set E')).ncard : ℤ) - 3) := by
  let e : {C : Face Y // C.rank = 3 ∧ y ∈ (C : Set E')} ≃
      {C : Face (φ '' Y) // C.rank = 3 ∧ φ y ∈ (C : Set E)} :=
    (faceImage φ hφ Y).toEquiv.subtypeEquiv fun G ↦ by
      change G.rank = 3 ∧ y ∈ (G : Set E') ↔
        (faceImage φ hφ Y G).rank = 3 ∧ φ y ∈ φ '' (G : Set E')
      rw [rank_faceImage, hφ.mem_set_image]
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun C ↦ ?_
  change (((extremePoints ℝ (φ '' (C.1 : Set E'))).ncard : ℤ) - 3) = _
  rw [extremePoints_image_of_injective φ hφ, Set.ncard_image_of_injective _ hφ]

/-- The polar inequality for `φ '' Y` at `φ y` is the polar inequality for `Y` at `y`. -/
private theorem polar_inequality_image_iff (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    (Y : Set E') (y : E') :
    (((Nat.card {G : Face (φ '' Y) // G.rank = 2 ∧ φ y ∈ (G : Set E)} : ℤ) - 3) +
        ∑ᶠ C : {C : Face (φ '' Y) // C.rank = 3 ∧ φ y ∈ (C : Set E)},
          (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) ≤
      ((extremePoints ℝ (φ '' Y)).ncard : ℤ) - 4) ↔
    (((Nat.card {G : Face Y // G.rank = 2 ∧ y ∈ (G : Set E')} : ℤ) - 3) +
        ∑ᶠ C : {C : Face Y // C.rank = 3 ∧ y ∈ (C : Set E')},
          (((extremePoints ℝ (C : Set E')).ncard : ℤ) - 3) ≤
      ((extremePoints ℝ Y).ncard : ℤ) - 4) := by
  rw [natCard_edges_mem_image φ hφ, finsum_ncard_image φ hφ,
    extremePoints_image_of_injective φ hφ, Set.ncard_image_of_injective _ hφ]

/-- The polar inequality for a polytope `Y` with a core point, transported to `φ '' Y`. -/
private theorem polar_inequality_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (φ : V →ᵃ[ℝ] E) (hφ : Function.Injective φ) {Y : Set V}
    (hY : PolytopeSet Y) (hfull : FullDim Y) (hV : finrank ℝ V = 3) {y : V}
    (hy : y ∈ extremePoints ℝ Y) :
    ((Nat.card {G : Face (φ '' Y) // G.rank = 2 ∧ φ y ∈ (G : Set E)} : ℤ) - 3) +
        ∑ᶠ C : {C : Face (φ '' Y) // C.rank = 3 ∧ φ y ∈ (C : Set E)},
          (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) ≤
      ((extremePoints ℝ (φ '' Y)).ncard : ℤ) - 4 := by
  obtain ⟨c, -, hc⟩ := hY.exists_core hfull
  let ψ : V →ᵃ[ℝ] V := (AffineEquiv.vaddConst ℝ c).symm.toAffineMap
  have hψ : Function.Injective ψ := (AffineEquiv.vaddConst ℝ c).symm.injective
  have hY0 : PolytopeSet (ψ '' Y) := hY.image ψ
  have hcore : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ ψ '' Y := core_image_sub hc
  have hy0 : ψ y ∈ extremePoints ℝ (ψ '' Y) := by
    rw [extremePoints_image_of_injective ψ hψ]
    exact mem_image_of_mem ψ hy
  exact (polar_inequality_image_iff φ hφ Y y).2
    ((polar_inequality_image_iff ψ hψ Y y).1 (polar_inequality_core hY0 hV hcore hy0))

end Transport

/-- **The polar inequality** `σ_x + ∑_{C ∋ x} λ_C ≤ α`, for a vertex `x` of
a three-polytope `X`. -/
theorem natCard_edges_mem_sub_three_add_finsum_le (hX : PolytopeSet X)
    (h3 : finrank ℝ (vectorSpan ℝ X) = 3) {x : E} (hx : x ∈ extremePoints ℝ X) :
    ((Nat.card {G : Face X // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3) +
        ∑ᶠ C : {C : Face X // C.rank = 3 ∧ x ∈ (C : Set E)},
          (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) ≤
      ((extremePoints ℝ X).ncard : ℤ) - 4 := by
  have hne : X.Nonempty := ⟨x, hx.1⟩
  obtain ⟨T, hT, himage, hY, hfull⟩ := hX.exists_injective_fullDim_preimage hne
  have : FiniteDimensional ℝ (vectorSpan ℝ X) := Module.finite_of_finrank_pos (by omega)
  have hx' : x ∈ T '' extremePoints ℝ (T ⁻¹' X) := by
    rw [← extremePoints_image_of_injective T hT, himage]
    exact hx
  obtain ⟨y, hy, rfl⟩ := hx'
  have := polar_inequality_of_injective T hT hY hfull h3 hy
  rwa [himage] at this

/-- **The incident-pair bound** `σ_x + λ_C ≤ min (α, β)`, for a vertex `x`
of a facet `C` of a three-polytope `X`. The bound by `α` is the polar inequality with `λ ≥ 0`
(`three_le_ncard_extremePoints_twoFace`); the bound by `β` is `natCard_rank_three_sub_four_eq`
with `σ ≥ 0` (`finrank_le_natCard_edges_mem`) and `η_C ≥ 0`
(`ncard_extremePoints_diff_le_natCard_add_one`). -/
theorem natCard_edges_mem_sub_three_add_le (hX : PolytopeSet X)
    (h3 : finrank ℝ (vectorSpan ℝ X) = 3) {C : Face X} (hC : C.rank = 3) {x : E}
    (hx : x ∈ extremePoints ℝ (C : Set E)) :
    ((Nat.card {G : Face X // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3) +
          (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) ≤
        ((extremePoints ℝ X).ncard : ℤ) - 4 ∧
      ((Nat.card {G : Face X // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3) +
          (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) ≤
        (Nat.card {G : Face X // G.rank = 3} : ℤ) - 4 := by
  have hsub : extremePoints ℝ (C : Set E) ⊆ extremePoints ℝ X := fun y hy ↦ by
    have := C.isFaceOf.extremePoints_eq (P := X)
    exact (this ▸ hy).2
  have hdeg : ∀ y ∈ extremePoints ℝ X,
      (0 : ℤ) ≤ (Nat.card {G : Face X // G.rank = 2 ∧ y ∈ (G : Set E)} : ℤ) - 3 := fun y hy ↦ by
    have := hX.finrank_le_natCard_edges_mem hy
    rw [h3] at this
    omega
  have hlam : ∀ D : Face X, D.rank = 3 → (0 : ℤ) ≤ ((extremePoints ℝ (D : Set E)).ncard : ℤ) - 3 :=
    fun D hD ↦ by
      have := three_le_ncard_extremePoints_twoFace hX D hD
      omega
  constructor
  · have h2 := hX.natCard_edges_mem_sub_three_add_finsum_le h3 (hsub hx)
    have hfin : (Function.support fun D : {D : Face X // D.rank = 3 ∧ x ∈ (D : Set E)} ↦
        (((extremePoints ℝ (D : Set E)).ncard : ℤ) - 3)).Finite := by
      have := hX.finite_face
      exact Set.toFinite _
    have := single_le_finsum (⟨C, hC, hx.1⟩ : {D : Face X // D.rank = 3 ∧ x ∈ (D : Set E)}) hfin
      fun D ↦ hlam D D.2.1
    linarith
  · have h2 := hX.natCard_rank_three_sub_four_eq h3 C hC
    have hη := hX.ncard_extremePoints_diff_le_natCard_add_one C
    have hη' : (((extremePoints ℝ X) \ (C : Set E)).ncard : ℤ) ≤
        (Nat.card {G : Face X // G.rank = 2 ∧ Disjoint (G : Set E) (C : Set E)} : ℤ) + 1 := by
      exact_mod_cast hη
    have hsum : (Nat.card {G : Face X // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3 ≤
        ∑ᶠ y ∈ extremePoints ℝ (C : Set E),
          ((Nat.card {G : Face X // G.rank = 2 ∧ y ∈ (G : Set E)} : ℤ) - 3) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (hX.extremePoints_finite.subset hsub)]
      exact Finset.single_le_sum (f := fun y ↦
        ((Nat.card {G : Face X // G.rank = 2 ∧ y ∈ (G : Set E)} : ℤ) - 3))
        (fun y hy ↦ hdeg y (hsub ((Set.Finite.mem_toFinset _).1 hy)))
        ((Set.Finite.mem_toFinset _).2 hx)
    linarith

end PolytopeSet

end KalaiD5
