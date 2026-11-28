module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBOrdinaryRadauResidualInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRadauOrdinaryTestInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRadauAdjointNestingInternal

/-! The source's full augmented Radau stability statement and the derived
homogeneous alternate inf-sup bound. No project axiom is introduced. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

/-- The original full discrete test product, with independent first spatial
and ordinary temporal factors, normalized by their true H and L²(V) norms. -/
noncomputable def planeNVBAugmentedRadauTestSupInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) : ℝ :=
  let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
  let S := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  let X := (Q.trialStageAmbientInternal p k P).2
  let tr := heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
    (heatAmbientAsWeakGraphInternal n₂ Ω T X)
  sSup (insert 0 {q : ℝ | ∃ (s : S) (v : Q.radauOrdinaryTestSpaceInternal p k),
    ‖s.val.value.val‖^2+‖v.val‖^2≤1 ∧
      q=|inner ℝ tr s.val.value.val + planeNVBOrdinaryRadauResidualInternal Q p k P
        (Q.radauOrdinaryFamilyEquivInternal p k v)|})

/-- The full augmented estimate of the Radau companion paper, retaining every
initial value and the first-slab weighted initial V norm. Family-uniform
constants and admissibility are supplied only at its cited use site. -/
def PlaneNVBAugmentedRadauInfSupInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (γ : ℝ) : Prop :=
  ∀ P : Q.trialStageInternal p k,
    let X := (Q.trialStageAmbientInternal p k P).2
    let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    γ*‖heatAmbientGraphPointInternal n₂ Ω T X‖ ≤
      planeNVBAugmentedRadauTestSupInternal Q p k P +
      Real.sqrt (Q.time.slabLength i)*‖PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i)‖

/-- Restricting the full augmented estimate to actual zero-initial trials
and moving the ordinary test through its proved adjoint bound gives the
uniform homogeneous alternate inf-sup inequality. -/
theorem planeNVBHomogeneousRadau_infSup_of_augmented_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (γ : ℝ) (hγ : PlaneNVBAugmentedRadauInfSupInternal Q p k γ)
    (x : Q.homogeneousGraphTrialInternal p k) :
    (γ/heatRadauAdjointOperatorBoundInternal (k.val-2))*‖x‖ ≤
      ‖(heatAmbientGraphBilinearInternal n₂ Ω T x.val).comp
        (Q.radauAdjointTestSpaceInternal p k).subtypeL‖ := by
  let C := heatRadauAdjointOperatorBoundInternal (k.val-2)
  have hC : 0<C := heatRadauAdjointOperatorBoundInternal_pos _
  let M := (heatAmbientGraphBilinearInternal n₂ Ω T x.val).comp
    (Q.radauAdjointTestSpaceInternal p k).subtypeL
  obtain ⟨P,hPx,hPzero⟩ := Q.homogeneousGraphTrial_fullStage_internal p k x
  have h := hγ P
  dsimp only at h
  rw [hPx,hPzero,norm_zero,mul_zero,add_zero] at h
  have htrace : heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
      (heatAmbientAsWeakGraphInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2)=0 := by
    have ht := Q.trialStageAmbient_initialTrace_internal p k P
    dsimp only at ht
    rw [hPzero] at ht
    exact ht
  have hbound : planeNVBAugmentedRadauTestSupInternal Q p k P ≤ ‖M‖*C := by
    apply csSup_le (Set.insert_nonempty ..)
    intro q hq
    rcases hq with h0 | ⟨s,v,hsv,rfl⟩
    · exact h0 ▸ mul_nonneg M.opNorm_nonneg hC.le
    · rw [htrace,inner_zero_left,zero_add,planeNVBOrdinaryRadauResidual_eq_alternate_internal,hPx]
      have hv1 : ‖v.val‖ ≤ 1 := by nlinarith [sq_nonneg ‖s.val.value.val‖,norm_nonneg v.val]
      let z := Q.radauOrdinaryAlternateEquivInternal p k v
      have hzn : ‖z‖≤C := (Q.radauOrdinaryAlternate_norm_le_internal p k v).trans
        ((mul_le_mul_of_nonneg_left hv1 hC.le).trans_eq (mul_one _))
      exact (M.le_opNorm z).trans (mul_le_mul_of_nonneg_left hzn M.opNorm_nonneg)
  change (γ/C)*‖x‖ ≤ ‖M‖
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  exact h.trans hbound

end SpaceTimeOptimality.Optimality
