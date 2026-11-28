module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauSlabPairingAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointFormTransferInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceEquivInternal

/-! The original planar discrete temporal form on every full conforming
trial, and its exact expression as the heat form on the alternate test. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The literal ordinary Radau residual, with interpolation on the trial
stiffness term and the pivot pairing on the time derivative. -/
noncomputable def planeNVBOrdinaryRadauResidualInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k)
    (ψ : (i : Fin Q.time.slabCount) →
      Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i) : ℝ :=
  ∑ i : Fin Q.time.slabCount,
    ((∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
      (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val
      (PolynomialModule.eval t (ψ i).val).value.val) +
    (∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
      (PolynomialModule.eval t (Q.time.radauInterpolantPolynomialInternal i (k.val-2) (P.val i)).val)
      (PolynomialModule.eval t (ψ i).val)))

/-- Moving the Radau operator to the actual alternate test preserves the
form for every full trial polynomial family, including nonzero initial data. -/
theorem planeNVBOrdinaryRadauResidual_eq_alternate_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k)
    (ψ : (i : Fin Q.time.slabCount) →
      Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i) :
    let X := (Q.trialStageAmbientInternal p k P).2
    let v := Q.time.radauAdjointFamilyImageInternal (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)) ψ
    planeNVBOrdinaryRadauResidualInternal Q p k P ψ =
      heatAmbientGraphBilinearInternal n₂ Ω T (heatAmbientGraphPointInternal n₂ Ω T X) v.val := by
  intro X v
  let j := k.val-2
  let g (i) := Q.time.radauAdjointLocalInternal i j (ψ i).val
  have hg (i) : ⇑v.val =ᵐ[volume.restrict (Q.time.slab i)] g i :=
    Q.time.radauAdjointFamilyImage_ae_internal j _ _ ψ i
  let d : Lp (SpatialH10Dual n₂ Ω) 2 μT := X.val.2.val.2
  let z : Lp V₂ 2 μT := X.val.1
  have hz := Q.trialStageAmbient_value_slab_internal p k P
  have hderiv := (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1.2.2
  have hv := Q.time.sum_slab_inner_of_ae_internal z v.val _ g hz hg
  have hd := Q.time.sum_slab_dual_of_ae_internal n₂ Ω d v.val _ g hderiv hg
  have hform : heatAmbientGraphBilinearInternal n₂ Ω T (heatAmbientGraphPointInternal n₂ Ω T X) v.val =
      (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
        (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val (g i t).value.val) +
      (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ (PolynomialModule.eval t (P.val i)) (g i t)) := by
    change inner ℝ (heatTimeRieszInverseInternal n₂ Ω T d+z) v.val = _
    rw [inner_add_left,heatTimeRieszInverse_pair_internal,←hd,←hv]
    congr 1
  rw [hform,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hP (m) (hm : j+2<m) : (P.val i).coeff m=0 :=
    P.property.1 i m (by dsimp [j] at hm; have := k.property; omega)
  have hdP := heatPolynomialModuleDerivative_coeff_eq_zero (P.val i) (j+1) hP
  exact Q.time.radauAdjointLocal_heatResidual_eq_internal i j
    (spatialH10ValueContinuousInternal n₂ Ω)
    (heatPolynomialModuleDerivativeInternal (P.val i)) (P.val i) (ψ i).val hdP hP (ψ i).property.1

end SpaceTimeOptimality.Optimality
