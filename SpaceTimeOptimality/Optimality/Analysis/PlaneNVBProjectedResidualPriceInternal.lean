module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedResidualTimeEfficiencyInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferOscillationPriceInternal

/-! The actual core residual estimate with original-load oscillation
absorbed into the full spatial search price. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The same core residual bound in the exact physical search-price form.
Its constant precedes the fine solve, candidate mesh, horizon and data. -/
theorem planeNVBProjected_residualSearchPrice_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) :
    ∃ Ceff : ℝ, 0 < Ceff ∧
      ∀ {T : {t : ℝ // 0 < t}}
        (F : TimePartition T)
        (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (j : ℕ) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
        (hx : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
        (I : TimePartition T) (i : Fin I.slabCount)
        (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))),
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let D := heatPolynomialModuleDerivativeInternal B
        let Cell (n : Fin M.val.leafNodes.length) :=
          (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
        let R (n : Fin M.val.leafNodes.length) (s : ℝ) :=
          M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
            (PolynomialModule.eval s D).val.value.val
        let u := heatActualSolutionInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T x f
        let y : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)) := u.val.1
        let du : Lp (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
        let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let cellMass (s : ℝ) := ∑ n : Fin M.val.leafNodes.length,
          volume.real (Cell n) * ‖R n s‖ ^ 2
        let faceMass (s : ℝ) := ∑ e : M.directedFacetIndexInternal,
          Real.sqrt (volume.real (Cell e.1)) *
            ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
              (PolynomialModule.eval s B)‖ ^ 2
        let err (s : ℝ) :=
          ‖du s - J (PolynomialModule.eval s D).val.value.val‖ ^ 2 +
          ‖y s - (PolynomialModule.eval s B).val‖ ^ 2
        (∫ s in I.slab i, cellMass s + faceMass s) ≤
          Ceff * ((∫ s in I.slab i, err s) +
            (planeNVBSearchCellForestPriceInternal F MF j p x hx f I i M : ℝ)) := by
  obtain ⟨C,hC,heff⟩ := planeNVBProjected_residualTimeEfficiency_internal (a:=a) p
  refine ⟨C,hC,?_⟩
  intro T F MF j x hx I i M W f B D Cell R u y du J cellMass faceMass err
  have h := heff I i M W f x
  have ho := (planeNVBSpatialTransfer_oscillationPrice_internal F MF j p x hx f I i M).2
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ho) hC.le)

end SpaceTimeOptimality.Optimality
