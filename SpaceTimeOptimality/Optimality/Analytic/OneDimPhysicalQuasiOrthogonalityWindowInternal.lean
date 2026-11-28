module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAuxiliaryFinitePairWindowInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimOverlayCommonLoadEquationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousRadauInfSupTransferInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousGalerkinPairDimensionInternal

/-! Quasi-orthogonality on the actual interval heat spaces. The constant is
selected before the nested mesh block, forcing, initial value and levels.
The separate augmented stability premise is the physical Radau estimate. -/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- The graph point of the actual selected solution with the common lift
subtracted. This definition is independent of the terminal overlay. -/
noncomputable def oneDimSelectedShiftedGraphPointInternal
    (M : Mesh) (u₀ : SpatialH10 n₁ Ω)
    (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) : HeatAmbientGraphCoordinatesInternal n₁ Ω T :=
  (oneDimShiftedAlternateGalerkin_selected_internal P p k u₀ h₀ Cg Cr hP M f).choose.val

/-- For an actual nested sequence of source comparison meshes, the energy
of its solution increments is bounded by a sublinear coefficient times the
endpoint graph change and the full dual projected load change. -/
theorem oneDimPhysicalQuasiOrthogonality_window_internal
    (γ : ℝ) (hγ : 0<γ) :
    ∃ c : ℕ → ℝ, (∀ N,0<c N) ∧ Tendsto (fun N : ℕ => c N/(N:ℝ)) atTop (𝓝 0) ∧
    ∀ (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT) (M : ℕ → Mesh) (ℓ N : ℕ),
      let I := Finset.Icc ℓ (ℓ+N+1)
      (∀ i∈I, ∀ j∈I, i≤j → (M i).val.Reachable k (M j).val) →
      (∀ i∈I, OneDimAugmentedRadauInfSupInternal (M i).val p k γ) →
      let x i := oneDimSelectedShiftedGraphPointInternal P p k Cg Cr hP (M i) u₀ h₀ f
      let d i := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ (M i).val (M i).property.1 f).choose
      (∑ i ∈ Finset.Ico ℓ (ℓ+N+1), ‖x (i+1)-x i‖^2) ≤
        c N*(‖x (ℓ+N+1)-x ℓ‖^2+‖d (ℓ+N+1)-d ℓ‖^2) := by
  let α := γ / heatRadauAdjointOperatorBoundInternal (k.val-2)
  have hα : 0<α := div_pos hγ (heatRadauAdjointOperatorBoundInternal_pos _)
  obtain ⟨c,hc,hlim,hwindow⟩ := heatAuxiliaryFinitePairWindow_internal.{0,0} 2 α zero_lt_two hα
  refine ⟨c,hc,hlim,?_⟩
  intro u₀ h₀ f M ℓ N I hnest hstab x d
  letI := spatialH10DualRieszInnerInternal n₁ Ω
  letI : CompleteSpace (SpatialH10Dual n₁ Ω) := by unfold SpatialH10Dual; infer_instance
  let F := (M (ℓ+N+1)).val
  let S := oneDimConformingFESpaceSubmodule domain roots p F.quasiOrthogonalityOverlayInternal
  letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
  let B := heatAmbientGraphBilinearInternal n₁ Ω T
  let X i := oneDimHomogeneousGraphTrialInternal (M i).val p k
  let Y i := (M i).val.radauAdjointTestSpaceInternal p k
  let G i := (M i).val.time.overlayPolynomialLoadSpaceInternal k.val S
  let R : SpatialH10Dual n₁ Ω →L[ℝ] SpatialH10 n₁ Ω := heatOverlayLoadRieszInternal S
  let q i := R.compLp (d i)
  let g := R.compLp (oneDimCommonShiftedLoadInternal P p k u₀ h₀ f)
  have hF (i) (hi : i∈I) : (M i).val.Reachable k F :=
    hnest i hi (ℓ+N+1) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩) (Finset.mem_Icc.mp hi).2
  have hdim i := oneDimHomogeneousGalerkinPair_finite_same_finrank_internal (M i).val p k
  have hx i := oneDimShiftedAlternateGalerkin_selected_internal P p k u₀ h₀ Cg Cr hP (M i) f
  have hresult := hwindow (HeatAmbientGraphCoordinatesInternal n₁ Ω T) (Lp (SpatialH10 n₁ Ω) 2 μT) B ℓ N X Y G g x q
    (B.opNorm_le_bound (by norm_num) (heatAmbientGraphBilinear_norm_le_internal n₁ Ω T))
    (fun i _ => (hdim i).1) (fun i _ => (hdim i).2.1)
    (fun i _ => (M i).val.time.overlayPolynomialLoadSpace_finiteDimensional_internal k.val S)
    (fun i _ => (hdim i).2.2)
    (fun i hi => oneDimHomogeneousRadau_infSup_of_augmented_internal (M i).val p k γ (hstab i hi))
    (fun i hi j hj hij => oneDimHomogeneousGraphTrial_mono_internal (M i).val p k (M j).val (hnest i hi j hj hij))
    (fun i hi j hj hij => OneDimSpaceTimeMesh.radauAdjointTestSpace_mono_internal p k (hnest i hi j hj hij))
    (fun i hi j hj hij => (M i).val.time.overlayPolynomialLoadSpace_mono_internal k.val S (M j).val.time (fun l => by
      obtain ⟨a,ha,_⟩ := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k (M i).val (M j).val (hnest i hi j hj hij)).2 l
      exact ⟨a,ha⟩))
    (fun i _ => (hx i).choose.property)
    (fun i _ => oneDimShiftedRestrictedOverlayLoad_mem_internal (M i).val F p k P u₀ h₀ (M i).property.1 f)
    (fun i hi v => ((hx i).choose_spec.2 v).trans (oneDimRestrictedOverlayLoad_pair_internal (M i).val F p k (hF i hi) (d i) v).symm)
    (fun i _ => oneDimOverlayShiftedLoad_common_pairing_internal P F p k u₀ h₀ f (M i).val (M i).property.1)
  have hq : ‖q (ℓ+N+1)-q ℓ‖ ≤ ‖d (ℓ+N+1)-d ℓ‖ := by
    change ‖R.compLpL 2 μT (d (ℓ+N+1))-R.compLpL 2 μT (d ℓ)‖ ≤ _
    rw [← map_sub]
    exact heatOverlayLoadRiesz_time_norm_le_internal S _
  have hqs := pow_le_pow_left₀ (norm_nonneg (q (ℓ+N+1)-q ℓ)) hq 2
  exact hresult.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (‖x (ℓ+N+1)-x ℓ‖^2)) hqs) (hc N).le)

end SpaceTimeOptimality.Optimality
