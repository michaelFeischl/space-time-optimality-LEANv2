module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAuxiliaryFinitePairWindowInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBOverlayCommonLoadInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedRadauInfSupInternal

/-! The actual planar finite-window quasi-orthogonality inequality, with a
single sublinear coefficient before all mesh histories and physical data. -/

public section

open Set Filter MeasureTheory TopologicalSpace Topology

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "D₂" => SpatialH10Dual n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The actual solution increments on every nested admissible planar
window satisfy a uniform sublinear bound by endpoint solution and actual
full-dual projected-load differences. Stability is the full augmented source
estimate, not an assumed homogeneous or auxiliary inf-sup inequality. -/
theorem planeNVBPhysicalQuasiOrthogonality_window_internal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (γ : ℝ) (hγ : 0<γ) :
    ∃ c : ℕ → ℝ, (∀ N,0<c N) ∧ Tendsto (fun N : ℕ => c N/(N:ℝ)) atTop (𝓝 0) ∧
    ∀ (P : SpaceTime) (x : V₂)
      (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 μT)
      (M : ℕ → PlaneNVBSpaceTimeMeshV2.ComparisonMeshInternal k Cg Cr P) (ℓ N : ℕ),
      let I := Finset.Icc ℓ (ℓ+N+1)
      (∀ i∈I,∀ j∈I,i≤j → Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) (M i).val (M j).val) →
      (∀ i∈I,PlaneNVBAugmentedRadauInfSupInternal (M i).val p k γ) →
      let hxM i := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k (M i).property.1 p hx
      let z i := heatAmbientGraphPointInternal n₂ Ω T
        (planeNVBSelectedAmbientXInternal (M i).val.time (M i).val.spatial (k.val-2) p x (hxM i) f)
      let d i := (planeNVBSelectedAlternateGalerkin_internal (M i).val.time (M i).val.spatial
        (k.val-2) p x (hxM i) f).choose
      (∑ i∈Finset.Ico ℓ (ℓ+N+1),‖z (i+1)-z i‖^2) ≤
        c N*(‖z (ℓ+N+1)-z ℓ‖^2+‖d (ℓ+N+1)-d ℓ‖^2) := by
  let α := γ/heatRadauAdjointOperatorBoundInternal (k.val-2)
  have hα : 0<α := div_pos hγ (heatRadauAdjointOperatorBoundInternal_pos _)
  obtain ⟨c,hc,hlim,hwindow⟩ := heatAuxiliaryFinitePairWindow_internal.{0,0} 2 α zero_lt_two hα
  refine ⟨c,hc,hlim,?_⟩
  intro P x hx f M ℓ N I hnest hstab hxM z₀ d₀
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
  obtain ⟨X,hX,htrace,hload⟩ := P.overlayCommonLoad_galerkin_internal k p x hx
  let G := (show Lp D₂ 2 μT from X.val.2.val.2)+(heatVariationalLaplacianInternal n₂ Ω).compLp X.val.1
  let F := (M (ℓ+N+1)).val
  let S := planeNVBConformingFESubmoduleInternal p F.quasiOrthogonalityOverlayInternal
  letI : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p _
  let R : D₂ →L[ℝ] V₂ := heatOverlayLoadRieszInternal S
  let B := heatAmbientGraphBilinearInternal n₂ Ω T
  let W i := (M i).val.homogeneousGraphTrialInternal p k
  let Y i := (M i).val.radauAdjointTestSpaceInternal p k
  let Z i := (M i).val.time.overlayPolynomialLoadSpaceInternal k.val S
  let z i := z₀ i-heatAmbientGraphPointInternal n₂ Ω T X
  let d i := d₀ i-G
  let q i := R.compLp (d i)
  let g := R.compLp ((spatialGelfandPivotCLMInternal n₂ Ω).compLp f-G)
  have hF (i) (hi : i∈I) : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) (M i).val F :=
    hnest i hi (ℓ+N+1) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩) (Finset.mem_Icc.mp hi).2
  have hdim i := (M i).val.homogeneousGalerkinPair_finite_same_finrank_internal p k
  have hs (i) (hi : i∈I) := (hload F).2 f (M i).val (M i).property.1 (hF i hi)
  have hresult := hwindow (HeatAmbientGraphCoordinatesInternal n₂ Ω T) (Lp V₂ 2 μT) B ℓ N W Y Z g z q
    (B.opNorm_le_bound (by norm_num) (heatAmbientGraphBilinear_norm_le_internal n₂ Ω T))
    (fun i _ => (hdim i).1) (fun i _ => (hdim i).2.1)
    (fun i _ => (M i).val.time.overlayPolynomialLoadSpace_finiteDimensional_internal k.val S)
    (fun i _ => (hdim i).2.2)
    (fun i hi => planeNVBHomogeneousRadau_infSup_of_augmented_internal (M i).val p k γ (hstab i hi))
    (fun i hi j hj hij => (M i).val.homogeneousGraphTrial_mono_internal (M j).val p k (hnest i hi j hj hij))
    (fun i hi j hj hij => PlaneNVBSpaceTimeMeshV2.radauAdjointTestSpace_mono_internal p k (hnest i hi j hj hij))
    (fun i hi j hj hij => (M i).val.time.overlayPolynomialLoadSpace_mono_internal k.val S (M j).val.time (fun l => by
      obtain ⟨v,hv,_⟩ := (PlaneNVBSpaceTimeMeshV2.reachable_parent_internal (hnest i hi j hj hij)).2 l
      exact ⟨v,hv⟩))
    (fun i hi => (hs i hi).1)
    (fun i hi => (hs i hi).2.1)
    (fun i hi v => (hs i hi).2.2.2.1 v)
    (fun i hi w => (hs i hi).2.2.2.2.1 w)
  have hq : ‖q (ℓ+N+1)-q ℓ‖ ≤ ‖d₀ (ℓ+N+1)-d₀ ℓ‖ := (hload F).1 (d₀ ℓ) (d₀ (ℓ+N+1))
  have hqs := pow_le_pow_left₀ (norm_nonneg (q (ℓ+N+1)-q ℓ)) hq 2
  have bound := hresult.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (‖z (ℓ+N+1)-z ℓ‖^2)) hqs) (hc N).le)
  have diff (i j : ℕ) : z j-z i=z₀ j-z₀ i := by dsimp [z]; abel
  simpa only [diff] using bound

end SpaceTimeOptimality.Optimality
