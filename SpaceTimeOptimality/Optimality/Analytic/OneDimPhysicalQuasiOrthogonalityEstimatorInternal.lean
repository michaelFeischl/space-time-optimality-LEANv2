module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimNestedGraphEstimatorEndpointInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimProjectedDataEstimatorEndpointInternal

/-! The physical interval form of quasi-orthogonality (A3) in the Radau
companion and in the proof of nested refinement reduction. -/

public section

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

/-- The source's A3 sum, with one sublinear function for all nested mesh
blocks, forcing terms, resolved initial values, and selected solutions.
The input estimates are the augmented Radau stability, coarse reliability
and fine quasi-best approximation. -/
theorem oneDimPhysicalQuasiOrthogonality_estimator_internal
    (γ R K : ℝ) (hγ : 0<γ) (hR : 0≤R) (hK : 0≤K) :
    ∃ c : ℕ → ℝ, (∀ N,0<c N) ∧ Tendsto (fun N : ℕ => c N/(N:ℝ)) atTop (𝓝 0) ∧
    ∀ (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
      (u : HeatAmbientXFTCIntersection n₁ Ω T) (_hu : OneDimExactWeakHeatSolutionInternal f u₀.value.val u)
      (M : ℕ → Mesh) (ℓ N : ℕ),
      let I := Finset.Icc ℓ (ℓ+N+1)
      (∀ i∈I, ∀ j∈I, i≤j → (M i).val.Reachable k (M j).val) →
      (∀ i∈I, OneDimAugmentedRadauInfSupInternal (M i).val p k γ) →
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R (M ℓ) u₀ f hf →
      OneDimCitedQuasiBestAtInternal P p k Cg Cr hP K (M (ℓ+N+1)) u₀ f →
      let z i := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP (M i) f u₀.value.val
      let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP (M ℓ) f u₀.value.val hf
      (∑ i ∈ Finset.Ico ℓ (ℓ+N+1), ‖z (i+1)-z i‖^2) ≤ c N*η^2 := by
  obtain ⟨c,hc,hlim,hwindow⟩ := oneDimPhysicalQuasiOrthogonality_window_internal P p k Cg Cr hP γ hγ
  let A := 2*R^2*(1+K)^2+1
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨fun N => A*c N,fun N => mul_pos hA (hc N),?_,?_⟩
  · simpa only [mul_div_assoc,mul_zero] using hlim.const_mul A
  intro u₀ h₀ f hf u hu M ℓ N I hnest hstab hrel hbest z η
  letI := spatialH10DualRieszInnerInternal n₁ Ω
  letI : CompleteSpace (SpatialH10Dual n₁ Ω) := by unfold SpatialH10Dual; infer_instance
  let x i := oneDimSelectedShiftedGraphPointInternal P p k Cg Cr hP (M i) u₀ h₀ f
  let d i := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ (M i).val (M i).property.1 f).choose
  have href := hnest ℓ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩) (ℓ+N+1)
    (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩) (by omega)
  have h₁ := oneDimNestedGraphEndpoint_le_estimator_internal P p k Cg Cr hP (M ℓ) (M (ℓ+N+1))
    href u₀ h₀ f hf u hu R K hR hK hrel hbest
  have h₂ := oneDimProjectedData_endpoint_le_estimator_internal P p k Cg Cr hP (M ℓ) (M (ℓ+N+1)) href u₀ h₀ f hf
  calc
    _ = ∑ i ∈ Finset.Ico ℓ (ℓ+N+1), ‖x (i+1)-x i‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun y => ‖y‖^2) (oneDimShiftedGraphPoint_increment_internal P p k Cg Cr hP
        (M i) (M (i+1)) u₀ h₀ f).symm
    _ ≤ c N*(‖x (ℓ+N+1)-x ℓ‖^2+‖d (ℓ+N+1)-d ℓ‖^2) := hwindow u₀ h₀ f M ℓ N hnest hstab
    _ ≤ c N*(2*R^2*(1+K)^2*η^2+η^2) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (hc N).le
    _ = A*c N*η^2 := by dsimp only [A]; ring

end SpaceTimeOptimality.Optimality
