module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferFineFieldInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedAlternateMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauSlabPairingAssemblyInternal

/-! The actual planar physical Radau solution satisfies the ordinary global
heat equation against every alternate test, with the true projected load. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
  {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The projected load is uniquely characterized on every physical slab.
The same load and the actual selected solution satisfy the global Galerkin
equation for all members of the full alternate test subspace. -/
theorem planeNVBSelectedAlternateGalerkin_internal
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {d : ℕ // 1 ≤ d}) (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, I.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) :
    let J := spatialGelfandPivotCLMInternal n₂ Ω
    let H := fun i => (heatTemporalProjectLoadOnSlab n₂ Ω T I (j + 2) f i).val
    let D := I.radauAdjointTestSpaceInternal j
      (fun i => planeNVBConformingFESubmoduleInternal p (M i))
      (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i))
    let u := planeNVBSelectedAmbientXInternal I M j p x hx f
    ∃! d : Lp (SpatialH10Dual n₂ Ω) 2 μT,
      (∀ i, ⇑d =ᵐ[volume.restrict (I.slab i)] fun t => J (PolynomialModule.eval t (H i))) ∧
      ∀ v : D, heatAmbientGraphBilinearInternal n₂ Ω T
        (heatAmbientGraphPointInternal n₂ Ω T u) v.val =
          heatTimeDualPairingInternal n₂ Ω T d v.val := by
  classical
  intro J H D u
  let F := fun i => PolynomialModule.map ℝ J.toLinearMap (H i)
  let hm (i : Fin I.slabCount) := heatPolynomialModule_eval_memLp_Ioc_internal
    (F i) _ _ (I.cut_strictMono i.castSucc_lt_succ)
  obtain ⟨d, hd, unique⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T I
    (fun i => (hm i).toLp (fun t => PolynomialModule.eval t (F i)))
  have hde (i) : ⇑d =ᵐ[volume.restrict (I.slab i)]
      fun t => J (PolynomialModule.eval t (H i)) := by
    exact ((MemLp.toLp_eq_toLp_iff ..).mp (hd i)).trans
      (.of_forall fun t => PolynomialModule.eval_map ℝ J.toLinearMap (H i) t)
  refine ⟨d, ⟨hde, ?_⟩, ?_⟩
  · intro v
    let ψ := fun i => (v.property i).choose
    let g := fun i => I.radauAdjointLocalInternal i j (ψ i)
    have htest (i) := (v.property i).choose_spec
    have hg (i) : ⇑v.val =ᵐ[volume.restrict (I.slab i)] g i := (htest i).2
    have solve := planeNVB_projectedTime_existsUnique_internal I M j p x hx f
    let B := solve.choose
    have hB := solve.choose_spec.1
    have hder := (heatPhysicalProjectedTime_ambient_existsUnique_internal n₂ Ω I j _ _
      x f B hB).choose_spec.1.2
    let du : Lp (SpatialH10Dual n₂ Ω) 2 μT := u.val.2.val.2
    let vu : Lp V₂ 2 μT := u.val.1
    let V := spatialH10ValueContinuousInternal n₂ Ω
    have hdu (i) : ⇑du =ᵐ[volume.restrict (I.slab i)] fun t =>
        J (V (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (B i)))) := hder i
    have hvu (i) : ⇑vu =ᵐ[volume.restrict (I.slab i)] fun t =>
        PolynomialModule.eval t (B i) :=
      planeNVBSpatialTransfer_selectedValue_slab_internal I M j p x hx f i
    have hleft := I.sum_slab_dual_of_ae_internal n₂ Ω du v.val _ g hdu hg
    have hvalue := I.sum_slab_inner_of_ae_internal vu v.val _ g hvu hg
    have hright := I.sum_slab_dual_of_ae_internal n₂ Ω d v.val _ g hde hg
    change inner ℝ (heatTimeRieszInverseInternal n₂ Ω T du + vu) v.val = _
    rw [inner_add_left, heatTimeRieszInverse_pair_internal, ← hleft, ← hvalue,
      ← hright, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have heq := hB.choose_spec.2 i
    have hψ := (htest i).1
    have moment := heatPhysicalProjectedSlab_alternateMoment_internal n₂ Ω I i j _ _
      (hB.choose i.castSucc) f (B i) heq.1 (ψ i) hψ.1 hψ.2.1 hψ.2.2
    have pair (h : SpatialL2 n₂ Ω) (z : V₂) :
        (show V₂ →L[ℝ] ℝ from J h) z = inner ℝ h (V z) :=
      spatialGelfandPivotCLMInternal_apply_apply n₂ Ω h z
    simp_rw [pair]
    exact moment
  · intro e he
    apply unique e
    intro i
    apply (MemLp.toLp_eq_toLp_iff ..).mpr
    exact (he.1 i).trans (.of_forall fun t =>
      (PolynomialModule.eval_map ℝ J.toLinearMap (H i) t).symm)

end SpaceTimeOptimality.Optimality
