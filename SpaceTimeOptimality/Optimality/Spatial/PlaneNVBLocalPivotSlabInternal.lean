module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalPivotKernelInternal

/-! A single fixed-forest pivot constant on all reverse-CFL core meshes. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

noncomputable def planeNVBLocalPivotConstantInternal (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (p : {q : ℕ // 1≤q}) (h : PlaneNVBLocalScottZhangFamilyInternal a p) : ℝ :=
  (planeNVBLocalPivot_twoPowers_internal a p h).choose

theorem PlaneNVBMeshV2.localPivot_reverseCFL_internal (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (h : PlaneNVBLocalScottZhangFamilyInternal a p) (s Cr : ℝ)
    (hs : 0≤s) (hr : 0≤Cr)
    (hd : ∀ l : Fin M.val.leafNodes.length,Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior^2≤Cr*s)
    (g : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (hg : M.massProjectorInternal p g=0) :
    let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
      (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    ‖J g‖≤(planeNVBLocalPivotConstantInternal a p h*Cr)*s*‖g‖ := by
  intro J
  let H := Real.sqrt (Cr*s)
  have hH : H^2=Cr*s := Real.sq_sqrt (mul_nonneg hr hs)
  have hdiam l : Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior≤H := by
    apply (sq_le_sq₀ Metric.diam_nonneg (Real.sqrt_nonneg _)).mp
    exact (hd l).trans_eq hH.symm
  have hb := (planeNVBLocalPivot_twoPowers_internal a p h).choose_spec.2 M H (Real.sqrt_nonneg _) hdiam g hg
  have he : J g=spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω g.value.val :=
    congrArg (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (spatialH10ValueContinuousInternal_apply ⟨2,Nat.zero_lt_succ 1⟩ Ω g)
  rw [he]
  change _≤planeNVBLocalPivotConstantInternal a p h*H^2*‖g‖ at hb
  rw [hH,← mul_assoc] at hb
  exact hb

end SpaceTimeOptimality.Optimality
