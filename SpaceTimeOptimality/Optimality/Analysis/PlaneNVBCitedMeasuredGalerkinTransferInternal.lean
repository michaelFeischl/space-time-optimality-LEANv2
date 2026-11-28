module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageEstimatorPerturbationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialEstimatorInternal

/-! Measured Galerkin transfer on a fixed planar comparison mesh. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- The selected estimator is bounded by the actual estimator of any same-trace
conforming trial, its graph distance to the fine solution, and the measured fine
estimator. The transfer constant precedes both meshes, the trial and the data. -/
theorem planeNVBCited_measuredGalerkinTransfer_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (Cstb : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) :
    let k : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p k →
    PlaneNVBCitedUniformQuasiBestInternal (a:=a) p k Cstb Cg Cr →
    ∃ L : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (F Q : P.ComparisonMeshInternal k Cg Cr),
      F.val.UsesMassProjectorStabilityInternal p Cstb →
      Q.val.UsesMassProjectorStabilityInternal p Cstb →
      ∀ (x : SpatialH10 n₂ Ω)
        (hxF : x ∈ planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (hxQ : x ∈ planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (v : Q.val.trialStageInternal p k),
      let z := heatAmbientGraphPointInternal n₂ Ω T (Q.val.trialStageAmbientInternal p k v).2
      z.snd = x.value.val →
      let hF := planeNVBComparison_timeRefinement_internal P k Cg Cr F
      let hQ := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
      let ηv := Real.sqrt (∑ i : Fin Q.val.time.slabCount,
        (planeNVBFEFullSlabIndicatorSqInternal P.time Q.val.time j hQ Q.val.spatial p i
          (Q.val.trialStage_existsUnique_slabTrial_internal p k v i).choose f hf).val)
      Q.val.measuredEstimatorInternal P.time j hQ p x hxQ f hf ≤ ηv + L.val *
        (‖planeNVBSelectedGraphPointInternal F.val.time F.val.spatial j p x hxF f - z‖ +
          F.val.measuredEstimatorInternal P.time j hF p x hxF f hf) := by
  intro k reliable quasiBest
  obtain ⟨R,hR⟩ := reliable
  obtain ⟨B,hB⟩ := quasiBest
  obtain ⟨C,hC,perturb⟩ := planeNVB_trialStage_estimator_perturbation_internal a p j Cg Cr
  let c := Real.sqrt 2*R.val
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) R.property.le
  let L := C*(B.val+1)*(1+c)
  have hL : 0<L := by
    exact mul_pos (mul_pos hC (by linarith only [B.property])) (by linarith only [hc])
  refine ⟨⟨L,hL⟩,?_⟩
  intro T P F Q sF sQ x hxF hxQ f hf v z hv hF hQ ηv
  let u := heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)
  let zQ := planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f
  let zF := planeNVBSelectedGraphPointInternal F.val.time F.val.spatial j p x hxF f
  let ηF := F.val.measuredEstimatorInternal P.time j hF p x hxF f hf
  let ηQ := Q.val.measuredEstimatorInternal P.time j hQ p x hxQ f hf
  let sol := Q.val.selectedAmbient_existsUnique_fullTrial_internal p j x hxQ f
  let s := sol.choose
  have hagree : (Q.val.trialStageAmbientInternal p k s).2 = planeNVBSelectedAmbientXInternal
      Q.val.time Q.val.spatial j p x hxQ f := sol.choose_spec.1.2
  have estimate := perturb P.time Q.val Q.property.2 hQ s v f hf
  rw [hagree] at estimate
  have hpool := Q.val.measuredEstimator_eq_selectedFullTrial_internal P.time j hQ p x hxQ f hf
  rw [← hpool] at estimate
  change |ηQ-ηv| ≤ C*‖zQ-z‖ at estimate
  have hbest : ‖u-zQ‖ ≤ B.val*‖u-z‖ := hB P Q sQ x hxQ f v hv
  have hrel : ‖u-zF‖ ≤ c*ηF := planeNVBCitedReliability_pooled_internal P p k Cg Cr R F x hxF f hf
    (hR Cstb P Cg Cr F sF x hxF f hf)
  have ηpos : 0≤ηF := F.val.measuredEstimator_nonneg_internal P.time j hF p x hxF f hf
  have distV : ‖u-z‖ ≤ (1+c)*(‖zF-z‖+ηF) := calc
    _ ≤ ‖u-zF‖+‖zF-z‖ := by simpa only [dist_eq_norm] using dist_triangle u zF z
    _ ≤ c*ηF+‖zF-z‖ := add_le_add hrel le_rfl
    _ ≤ _ := by nlinarith only [ηpos,mul_nonneg hc (norm_nonneg (zF-z))]
  have distQ : ‖zQ-z‖ ≤ (B.val+1)*‖u-z‖ := calc
    _ ≤ ‖zQ-u‖+‖u-z‖ := by simpa only [dist_eq_norm] using dist_triangle zQ u z
    _ ≤ B.val*‖u-z‖+‖u-z‖ := by rw [norm_sub_rev zQ u]; exact add_le_add hbest le_rfl
    _ = _ := by ring
  have hdiff := (le_abs_self (ηQ-ηv)).trans estimate
  have hdist := mul_le_mul_of_nonneg_left
    (distQ.trans (mul_le_mul_of_nonneg_left distV (by linarith only [B.property]))) hC.le
  change ηQ ≤ ηv + L*(‖zF-z‖+ηF)
  have hdiff' := hdiff.trans hdist
  simpa only [L,mul_assoc] using (sub_le_iff_le_add.mp hdiff').trans_eq (add_comm _ _)

end SpaceTimeOptimality.Optimality
