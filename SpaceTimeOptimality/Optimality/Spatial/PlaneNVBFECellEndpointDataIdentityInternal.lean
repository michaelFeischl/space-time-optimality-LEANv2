module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementPolynomialShiftInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellResidualTime
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrial
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal

/-! Exact endpoint and original-data energy of the physical finite-element cell residual. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- The actual same-load cell residual has exactly the source projected
endpoint energy and original data remainder, for every member of full Y_I. -/
theorem plane_nvb_fe_cell_residual_endpoint_data_identity_internal
    {Ω : TopologicalSpace.Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin (M i).val.leafNodes.length) :
    let N := M i
    let C := (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior
    let Z := Lp ℝ 2 (volume.restrict C)
    let L : PolynomialModule ℝ Z → Lp Z 2 (volume.restrict (I.slab i)) :=
      heatPolynomialModule_evalLp_Ioc_internal (E := Z)
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    let R : Lp Z 2 (volume.restrict (I.slab i)) :=
      planeNVBFECellResidualTimeInternal I N p B.val f i n
    let hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    let fI := ((Lp.memLp f).mono_measure hμ).toLp f
    let F : Lp Z 2 (volume.restrict (I.slab i)) := (N.cellL2RestrictionInternal (N.val.leafNodes.get n) (List.get_mem _ n)).compLp fI
    ∃ P Q : PolynomialModule ℝ Z,
      (∀ m,k.val<m → P.coeff m=0) ∧ (∀ m,k.val<m → Q.coeff m=0) ∧
      (∀ S : PolynomialModule ℝ Z,
        ((∀ m,k.val<m → S.coeff m=0) ∧
          (∀ U : PolynomialModule ℝ Z, (∀ m,k.val<m → U.coeff m=0) →
            ⟪R-L S,L U⟫_ℝ=0)) ↔ S=P) ∧
      (∀ S : PolynomialModule ℝ Z,
        ((∀ m,k.val<m → S.coeff m=0) ∧
          (∀ U : PolynomialModule ℝ Z, (∀ m,k.val<m → U.coeff m=0) →
            ⟪F-L S,L U⟫_ℝ=0)) ↔ S=Q) ∧
      R-L P=F-L Q ∧
      ‖I.endpointComplementProjection i k.val Z R‖^2 =
        ‖F-L Q‖^2+(I.cut i.succ-I.cut i.castSucc)/((k.val:ℝ)+1)^2 *
          ‖PolynomialModule.eval (I.cut i.succ) P‖^2 := by
  intro N C Z L R hμ fI F
  let S := planeNVBConformingFESubmoduleInternal p N
  let V := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  let restrictCell := N.cellL2RestrictionInternal (N.val.leafNodes.get n) (List.get_mem _ n)
  let Dp := PolynomialModule.map ℝ (((restrictCell.comp V).comp S.subtypeL).toLinearMap)
    (heatPolynomialModuleDerivativeInternal B.val)
  let Lap := PolynomialModule.map ℝ
    (N.cellCoordinateLaplacianLp_internal p (N.val.leafNodes.get n) (List.get_mem _ n)) B.val
  let D := Lap-Dp
  have hDp (m : ℕ) (hm : k.val<m) : (heatPolynomialModuleDerivativeInternal B.val).coeff m=0 :=
    heatPolynomialModuleDerivative_coeff_eq_zero B.val k.val
      (fun q hq => B.property.1 q (by omega)) m hm
  have hD (m : ℕ) (hm : k.val<m) : D.coeff m=0 := by
    change (N.cellCoordinateLaplacianLp_internal p (N.val.leafNodes.get n)
      (List.get_mem _ n)) (B.val.coeff m) -
        (((restrictCell.comp V).comp S.subtypeL).toLinearMap)
          ((heatPolynomialModuleDerivativeInternal B.val).coeff m)=0
    rw [B.property.1 m hm,hDp m hm,map_zero,map_zero,sub_self]
  have hR : R=F+L D := by
    change F-L Dp+L Lap=F+L (Lap-Dp)
    have hsub : L (Lap-Dp)=L Lap-L Dp := heatTimeMoment_evalLp_sub_internal _ _ _ Lap Dp
    rw [hsub]
    abel
  have h := heat_endpoint_complement_polynomial_shift_energy_internal (I.cut i.castSucc) (I.cut i.succ)
    (I.cut_strictMono i.castSucc_lt_succ) k.val F D hD
  change ∃ P Q : PolynomialModule ℝ Z, _ at h
  clear_value R
  rw [hR]
  exact h

end SpaceTimeOptimality.Optimality
