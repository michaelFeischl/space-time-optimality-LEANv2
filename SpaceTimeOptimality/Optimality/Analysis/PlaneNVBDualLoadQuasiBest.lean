module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBDualLoadGalerkin
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBUniformShapeInfSup
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBQuasiBestOfAugmented
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageDifferenceEnergyInternal

/-! Quasi-best approximation for the full dual load in the Radau companion paper, Theorem 3.8. -/

public section

open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₂ Ω
local notation "D" => SpatialH10Dual n₂ Ω
local notation "μ" => volume.restrict (Ioo (0:ℝ) T.val)

private theorem initialTrace_of_galerkin
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (x : V) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp D 2 μ) (S : Q.trialStageInternal p k) (hS : Q.IsDualLoadGalerkinSolution p k x f S) :
    (heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k S).2).snd = x.value.val := by
  let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
  let FE := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  let w := PolynomialModule.eval (Q.time.cut i.castSucc) (S.val i)
  have hw : w ∈ FE := S.property.2.1 i _ ⟨le_rfl,(Q.time.cut_strictMono i.castSucc_lt_succ).le⟩
  have hxFE : x ∈ FE := by
    change x ∈ (planeNVBConformingFESubmoduleInternal p (Q.spatial i) : Set V)
    rw [planeNVBConformingFESubmodule_coe_internal]
    exact hx
  let test : FE := ⟨w-x,FE.sub_mem hw hxFE⟩
  have hm := hS.1 test
  have ht : (heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k S).2).snd = w.value.val :=
    Q.trialStageAmbient_initialTrace_internal p k S
  rw [ht] at hm ⊢
  let L := spatialH10ValueContinuousInternal n₂ Ω
  change inner ℝ (L w) (L (w-x)) = inner ℝ (L x) (L (w-x)) at hm
  rw [map_sub] at hm
  change L w = L x
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [inner_sub_left,sub_eq_zero]
  exact hm

private theorem dualLoad_trial_distance
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (γ : {c : ℝ // 0<c}) (x : V) (f : Lp D 2 μ) (u : HeatAmbientXFTCIntersection n₂ Ω T) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let point (v : Q.trialStageInternal p k) := heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k v).2
    let U := heatAmbientGraphPointInternal n₂ Ω T u
    PlaneNVBAugmentedRadauInfSupInternal Q p k γ.val →
    (∀ v, heatAmbientGraphBilinearInternal n₂ Ω T U v = heatTimeDualPairingInternal n₂ Ω T f v) →
    ∀ (S w : Q.trialStageInternal p k), Q.IsDualLoadGalerkinSolution p k x f S →
    (point S).snd = (point w).snd →
      ‖U-point S‖ ≤ (1+2*heatRadauAdjointOperatorBoundInternal j/γ.val)*‖U-point w‖ := by
  intro k point U stable hu S w hS same
  let B := heatAmbientGraphBilinearInternal n₂ Ω T
  let C := heatRadauAdjointOperatorBoundInternal j
  have hC : 0<C := heatRadauAdjointOperatorBoundInternal_pos j
  let e := S-w
  have hsub : point e = point S - point w := Q.trialStageAmbient_graphPoint_sub_internal p k S w
  have tr : (point e).snd = 0 := by
    rw [hsub]
    exact sub_eq_zero.mpr same
  have hzero : let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
      PolynomialModule.eval (Q.time.cut i.castSucc) (e.val i) = 0 := by
    apply spatialH10ValueContinuousInternal_injective n₂ Ω
    rw [map_zero,spatialH10ValueContinuousInternal_apply]
    exact (Q.trialStageAmbient_initialTrace_internal p k e).symm.trans tr
  let b := 2*C*‖U-point w‖
  have bpos : 0≤b := mul_nonneg (mul_nonneg zero_le_two hC.le) (norm_nonneg _)
  have est : γ.val*‖point e‖≤b := by
    apply planeNVB_bound_homogeneous_trial Q p j γ.val b bpos stable e hzero
    intro z hz
    let ψ := Q.radauOrdinaryFamilyEquivInternal p k z
    let alt := Q.radauOrdinaryAlternateEquivInternal p k z
    obtain ⟨v,⟨hv,hn⟩,_⟩ := Q.time.radauPolynomialAdjoint_global_internal j z.val (fun i => (ψ i).val)
      (fun i => (ψ i).property.1) (fun i => (Q.radauOrdinary_polynomial_existsUnique_internal p k z i).choose_spec.1)
    have forms (Y : Q.trialStageInternal p k) := planeNVB_polynomialAdjoint_form Q p j Y z v hv
    have consistent : B (point S) v = B U v := (forms S).symm.trans
      ((planeNVBOrdinaryRadauResidual_eq_alternate_internal Q p k S ψ).trans
        ((hS.2 alt).trans ((Q.projectedDualLoadPair_eq_polynomialAdjoint p j f z v hv).trans (hu v).symm)))
    have he : planeNVBOrdinaryRadauResidualInternal Q p k e ψ = B (U-point w) v := by
      rw [forms e]
      change B (point e) v = _
      rw [hsub,map_sub,map_sub]
      exact congrArg (fun t => t-B (point w) v) consistent
    rw [he,← Real.norm_eq_abs]
    have vc : ‖v‖≤C := hn.trans ((mul_le_mul_of_nonneg_left hz hC.le).trans_eq (mul_one C))
    calc
      _ ≤ ‖B (U-point w)‖*‖v‖ := (B (U-point w)).le_opNorm v
      _ ≤ (2*‖U-point w‖)*C := mul_le_mul (heatAmbientGraphBilinear_norm_le_internal n₂ Ω T _)
        vc (norm_nonneg _) (by positivity)
      _ = b := by dsimp only [b]; ring
  have diff : ‖point S-point w‖ ≤ (2*C/γ.val)*‖U-point w‖ := by
    rw [←hsub,div_mul_eq_mul_div,le_div_iff₀ γ.property,mul_comm _ γ.val]
    exact est
  calc
    _ = ‖(U-point w)-(point S-point w)‖ := congrArg norm (by abel)
    _ ≤ ‖U-point w‖+‖point S-point w‖ := norm_sub_le ..
    _ ≤ ‖U-point w‖+(2*C/γ.val)*‖U-point w‖ := add_le_add le_rfl diff
    _ = _ := by ring

private theorem dualLoad_infimum_bound
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (γ : {c : ℝ // 0<c})
    (stable : PlaneNVBAugmentedRadauInfSupInternal Q p ⟨j+2,Nat.le_add_left 2 j⟩ γ.val) :
    let C := 1+2*heatRadauAdjointOperatorBoundInternal j/γ.val
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
      ∀ (x : V) (_ : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
        (f : Lp D 2 (volume.restrict (Ioo 0 T.val))) (u : HeatAmbientXFTCIntersection n₂ Ω T)
        (S : Q.trialStageInternal p k),
      let U := heatAmbientGraphPointInternal n₂ Ω T u
      let point (v : Q.trialStageInternal p k) :=
        heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k v).2
      (U.snd=x.value.val ∧ ∀ v, heatAmbientGraphBilinearInternal n₂ Ω T U v = heatTimeDualPairingInternal n₂ Ω T f v) →
      Q.IsDualLoadGalerkinSolution p k x f S →
      ‖U-point S‖ ≤ C*sInf {e : ℝ | ∃ w : Q.trialStageInternal p k,
        (point w).snd=x.value.val ∧ e=‖U-point w‖} := by
  intro C k x hx f u S U point hu hS
  have hC : 0<C := add_pos zero_lt_one (div_pos (mul_pos zero_lt_two (heatRadauAdjointOperatorBoundInternal_pos j)) γ.property)
  have trace := initialTrace_of_galerkin Q p k x hx f S hS
  rw [mul_comm C,←div_le_iff₀ hC]
  refine le_csInf ⟨‖U-point S‖,S,trace,rfl⟩ ?_
  rintro e ⟨w,hw,rfl⟩
  rw [div_le_iff₀ hC,mul_comm _ C]
  exact dualLoad_trial_distance Q p j γ x f u stable hu.2 S w hS (trace.trans hw.symm)

/-- On the fixed planar family, the graph error for every dual-valued load
satisfying the actual weak and discrete equations is bounded by the infimum
over all full trial stages with the prescribed initial trace. -/
theorem planeNVB_dualLoad_quasiBest
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (approx : PlaneNVBLocalScottZhangFamilyInternal a p) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      Q.IsAdmissibleInternal Cg Cr → Q.UsesMassProjectorStabilityInternal p Cs →
      ∀ (x : V) (_ : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
        (f : Lp D 2 (volume.restrict (Ioo 0 T.val))) (u : HeatAmbientXFTCIntersection n₂ Ω T)
        (S : Q.trialStageInternal p k),
      let U := heatAmbientGraphPointInternal n₂ Ω T u
      let point (v : Q.trialStageInternal p k) :=
        heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k v).2
      (U.snd=x.value.val ∧ ∀ v, heatAmbientGraphBilinearInternal n₂ Ω T U v = heatTimeDualPairingInternal n₂ Ω T f v) →
      Q.IsDualLoadGalerkinSolution p k x f S →
      ‖U-point S‖ ≤ C*sInf {e : ℝ | ∃ w : Q.trialStageInternal p k,
        (point w).snd=x.value.val ∧ e=‖U-point w‖} := by
  intro k
  obtain ⟨γ,stable⟩ := planeNVB_uniform_augmented_of_spatialApproximation a p j Cs Cg Cr approx
  let C := 1+2*heatRadauAdjointOperatorBoundInternal j/γ.val
  have hC : 0<C := add_pos zero_lt_one (div_pos (mul_pos zero_lt_two (heatRadauAdjointOperatorBoundInternal_pos j)) γ.property)
  refine ⟨C,hC,?_⟩
  intro T Q adm sites
  exact dualLoad_infimum_bound Q p j γ (stable Q adm sites)

/-- A common shape bound gives one quasi-best constant for every planar initial forest. -/
theorem planeNVB_shape_uniform_quasiBest
    (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (σ : {s : ℝ // 1 ≤ s}) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ.val →
      ∀ {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      Q.IsAdmissibleInternal Cg Cr → Q.UsesMassProjectorStabilityInternal p Cs →
      ∀ (x : SpatialH10 n₂ Ω) (_ : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
        (f : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (u : HeatAmbientXFTCIntersection n₂ Ω T)
        (S : Q.trialStageInternal p k),
      let U := heatAmbientGraphPointInternal n₂ Ω T u
      let point (v : Q.trialStageInternal p k) :=
        heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k v).2
      (U.snd=x.value.val ∧ ∀ v, heatAmbientGraphBilinearInternal n₂ Ω T U v = heatTimeDualPairingInternal n₂ Ω T f v) →
      Q.IsDualLoadGalerkinSolution p k x f S →
      ‖U-point S‖ ≤ C*sInf {e : ℝ | ∃ w : Q.trialStageInternal p k,
        (point w).snd=x.value.val ∧ e=‖U-point w‖} := by
  intro k
  obtain ⟨γ,stable⟩ := planeNVB_shape_uniform_augmented_infSup p j σ Cs Cg Cr
  let C := 1+2*heatRadauAdjointOperatorBoundInternal j/γ.val
  have hC : 0<C := add_pos zero_lt_one (div_pos (mul_pos zero_lt_two (heatRadauAdjointOperatorBoundInternal_pos j)) γ.property)
  refine ⟨C,hC,?_⟩
  intro Ω r a bounded shape T Q adm sites
  exact dualLoad_infimum_bound Q p j γ (stable shape Q adm sites)

end SpaceTimeOptimality.Optimality
