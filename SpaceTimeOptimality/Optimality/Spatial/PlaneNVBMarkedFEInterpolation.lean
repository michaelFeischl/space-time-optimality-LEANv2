module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedPolynomialField
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLipschitzDirichlet
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedSpatialInterpolation

/-! Continuous assembled interpolation into the physical conforming finite
element space and exact simultaneous reproduction on the marked cells. -/

public section

open Set Filter MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

variable {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

private theorem exists_marked_fe_representative (S : Finset (PlaneNVBNode r)) (p : {q : ℕ // 1 ≤ q})
    (u : SpatialL2 n₂ Ω) :
    ∃ v : planeNVBConformingFESubmoduleInternal p M,
      (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from v.val.value.val) x)
        =ᵐ[volume.restrict (Ω : Set NVBPlane)] M.markedPolynomialField S p.property u := by
  obtain ⟨K,h⟩ := M.markedPolynomialField_lipschitz S p.property u
  obtain ⟨v,hv⟩ := exists_spatialH10_of_lipschitz_zero_exterior Ω h (M.markedPolynomialField_zero_exterior S p.property u)
  refine ⟨⟨v,?_⟩,hv⟩
  apply (mem_heatCellwiseFESubmodule_internal n₂ Ω p M.val.cells.get v).mpr
  intro i
  obtain ⟨t,ht,hi⟩ := List.mem_map.mp (show M.val.cells.get i ∈ M.val.leafNodes.map
    (fun t => (a.nodeTriangle t).triangle.closedInterior) from List.get_mem _ _)
  rw [←hi]
  let q := M.markedCellPolynomial S p.property t u
  refine ⟨q.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property,?_⟩
  apply (hv.filter_mono (ae_mono Measure.restrict_le_self)).trans
  filter_upwards [ae_restrict_mem (μ:=volume.restrict (Ω : Set NVBPlane)) (a.nodeTriangle t).triangle.isClosed_closedInterior.measurableSet] with x hx
  exact M.markedPolynomialField_eq_on_cell S p.property u t ht x hx

/-- The physical cellwise interpolant is a continuous linear map from volume
data into the conforming Dirichlet space on every fixed mesh. -/
theorem exists_marked_fe_interpolation (S : Finset (PlaneNVBNode r)) (p : {q : ℕ // 1 ≤ q}) :
    ∃ L : SpatialL2 n₂ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M, ∀ u,
      (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from (L u).val.value.val) x)
        =ᵐ[volume.restrict (Ω : Set NVBPlane)] M.markedPolynomialField S p.property u := by
  classical
  let E := planeNVBConformingFESubmoduleInternal p M
  let Y := SpatialL2 n₂ Ω
  let μ := volume.restrict (Ω : Set NVBPlane)
  let V : E →L[ℝ] Y := (spatialH10ValueContinuousInternal n₂ Ω).comp E.subtypeL
  have inject : Function.Injective V := (spatialH10ValueContinuousInternal_injective n₂ Ω).comp Subtype.val_injective
  choose J good using M.exists_marked_fe_representative S p
  let Q := M.markedPolynomialField S p.property
  have valJ (u : Y) : ⇑(show Lp ℝ 2 μ from V (J u)) =ᵐ[μ] Q u := good u
  let L : Y →ₗ[ℝ] E :=
    { toFun := J
      map_add' := fun u v => by
        apply inject
        rw [map_add]
        apply Lp.ext
        apply (valJ (u+v)).trans
        rw [map_add]
        exact ((valJ u).add (valJ v)).symm.trans (Lp.coeFn_add (V (J u)) (V (J v))).symm
      map_smul' := fun c v => by
        apply inject
        rw [map_smul]
        apply Lp.ext
        exact (valJ (c • v)).trans (by
          rw [map_smul]
          exact ((valJ v).const_smul c).symm.trans (Lp.coeFn_smul c (V (J v))).symm) }
  let I := (Fin M.val.leafNodes.length) × TwoDimNVBTriangle.LatticeIndex p.val
  let B (i : Fin M.val.leafNodes.length) := a.nodeTriangle (M.val.leafNodes.get i)
  let W : Y →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun ib =>
    M.markedNodalValue S p.val ((B ib.1).latticePoint ib.2)
  have ker : LinearMap.ker W.toLinearMap ≤ LinearMap.ker L := by
    intro u hu
    change W u=0 at hu
    change L u=0
    apply inject
    rw [map_zero]
    apply Lp.ext
    apply (valJ u).trans
    refine (show Q u =ᵐ[μ] (0 : NVBPlane → ℝ) from ?_).trans (Lp.coeFn_zero ℝ 2 μ).symm
    apply Eventually.of_forall
    intro x
    by_cases h : ∃ t ∈ M.val.leafNodes,x ∈ (a.nodeTriangle t).triangle.closedInterior
    · obtain ⟨t,ht,hx⟩ := h
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      rw [show Q u x=_ from M.markedPolynomialField_eq_on_cell S p.property u _ (List.get_mem _ i) x hx]
      have null : (fun b : TwoDimNVBTriangle.LatticeIndex p.val => M.markedNodalValue S p.val ((B i).latticePoint b) u)=0 := by
        funext b
        exact congrFun hu (i,b)
      have zero : M.markedCellPolynomial S p.property (M.val.leafNodes.get i) u=0 := by
        change (B i).interpolateLattice p.property (fun b => M.markedNodalValue S p.val ((B i).latticePoint b) u)=0
        rw [null,map_zero]
      exact (congrArg (fun q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val =>
        MvPolynomial.eval (fun j => x j) q.val) zero).trans (by simp)
    · have hf : x ∉ (Ω : Set NVBPlane) := fun hx => by
        have c := subset_closure hx
        rw [←M.val.leafNodes_closed_cells_cover] at c
        exact h (by simpa only [mem_iUnion,exists_prop] using c)
      exact M.markedPolynomialField_zero_exterior S p.property u hf
  let A := ((LinearMap.ker W.toLinearMap).liftQ L ker).comp W.toLinearMap.quotKerEquivRange.symm.toLinearMap
  let R := W.codRestrict W.toLinearMap.range fun x => W.toLinearMap.mem_range_self x
  refine ⟨A.toContinuousLinearMap.comp R,fun u => ?_⟩
  have eq : A (R u) = J u := by
    change (LinearMap.ker W.toLinearMap).liftQ L ker (W.toLinearMap.quotKerEquivRange.symm ⟨W.toLinearMap u,_⟩) = J u
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  change (fun x => (show Lp ℝ 2 μ from (A (R u)).val.value.val) x) =ᵐ[μ] Q u
  rw [eq]
  exact good u

/-- The bounded conforming operator reproduces exactly the L² restrictions
on every marked cell whenever all marked restrictions are polynomial. -/
theorem exists_marked_fe_interpolation_reproducing
    (S : Finset (Fin M.val.leafNodes.length)) (p : {q : ℕ // 1≤q}) :
    let marks := S.image M.val.leafNodes.get
    ∃ L : SpatialL2 n₂ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M,
      (∀ u, (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from (L u).val.value.val) x)
        =ᵐ[volume.restrict (Ω : Set NVBPlane)] M.markedPolynomialField marks p.property u) ∧
      ∀ u : SpatialH10 n₂ Ω, (∀ i ∈ S, heatCellwiseDegreeLE n₂ Ω p
        (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior u) →
        ∀ i ∈ S, M.cellL2RestrictionInternal _ (List.get_mem _ i) (L u.value.val).val.value.val =
          M.cellL2RestrictionInternal _ (List.get_mem _ i) u.value.val := by
  classical
  intro marks
  obtain ⟨L,good⟩ := M.exists_marked_fe_interpolation marks p
  refine ⟨L,good,?_⟩
  intro u hp i hi
  let μ := volume.restrict (Ω : Set NVBPlane)
  let X := (show Lp ℝ 2 μ from u.value.val)
  let B (t : PlaneNVBNode r) := a.nodeTriangle t
  have poly (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes) (mark : t ∈ marks) :
      ∃ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val,
      (⇑X) =ᵐ[volume.restrict (B t).triangle.closedInterior] fun x => MvPolynomial.eval (fun j => x j) q.val := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mark
    obtain ⟨q,deg,hq⟩ := hp j hj
    let K := (B (M.val.leafNodes.get j)).triangle.closedInterior
    have eq : μ.restrict K = volume.restrict K := by
      rw [Measure.restrict_comm (B _).triangle.isClosed_closedInterior.measurableSet]
      exact Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem Ω.isOpen.measurableSet).filter_mono
        (ae_mono (M.leaf_volume_restrict_le_domain_internal _ ht)))
    exact ⟨⟨q,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr deg⟩,eq ▸ hq⟩
  let t := M.val.leafNodes.get i
  have ht : t ∈ M.val.leafNodes := List.get_mem _ i
  have marked : t ∈ marks := Finset.mem_image_of_mem _ hi
  obtain ⟨q,exactq⟩ := poly t ht marked
  have reproduce := M.markedCellPolynomial_eq marks p.property u poly t ht marked q exactq
  apply Lp.ext
  apply (M.cellL2Restriction_ae_internal t ht _).trans
  apply ((good u.value.val).filter_mono (ae_mono (M.leaf_volume_restrict_le_domain_internal t ht))).trans
  apply EventuallyEq.trans _ (exactq.symm.trans (M.cellL2Restriction_ae_internal t ht _).symm)
  filter_upwards [ae_restrict_mem (B t).triangle.isClosed_closedInterior.measurableSet] with x hx
  rw [M.markedPolynomialField_eq_on_cell marks p.property u.value.val t ht x hx,reproduce]

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
