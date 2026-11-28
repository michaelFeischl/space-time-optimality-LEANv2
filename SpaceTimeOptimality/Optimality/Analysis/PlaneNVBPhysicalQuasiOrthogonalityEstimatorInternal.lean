module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalQuasiOrthogonalityWindowInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBNestedGraphEstimatorEndpointInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedDataEndpointInternal

/-! Planar quasi-orthogonality in the actual starting measured estimator,
with one sublinear coefficient before all physical data and mesh blocks. -/

public section

open Set Filter MeasureTheory TopologicalSpace Topology

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The source A3 sum for every nested admissible planar block and the
actual selected Radau solutions. The explicit cited inputs are the full
augmented bound, starting reliability and terminal quasi-best approximation;
every carrier, endpoint and projected-data adapter is proved. -/
theorem planeNVBPhysicalQuasiOrthogonality_estimator_internal
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (γ : {c : ℝ // 0<c}) (R K : {c : ℝ // 0<c}) :
    ∃ c : ℕ → ℝ, (∀ N,0<c N) ∧ Tendsto (fun N : ℕ => c N/(N:ℝ)) atTop (𝓝 0) ∧
    ∀ (P : SpaceTime) (x : V₂)
      (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
      (M : ℕ → P.ComparisonMeshInternal k Cg Cr) (ℓ N : ℕ),
      let I := Finset.Icc ℓ (ℓ+N+1)
      let hxM i := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k (M i).property.1 p hx
      (∀ i∈I,∀ j∈I,i≤j → Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) (M i).val (M j).val) →
      (∀ i∈I,PlaneNVBAugmentedRadauInfSupInternal (M i).val p k γ.val) →
      PlaneNVBCitedReliabilityAtInternal P p k Cg Cr R (M ℓ) x (hxM ℓ) f hf →
      PlaneNVBCitedQuasiBestAtInternal P p k Cg Cr K (M (ℓ+N+1)) x (hxM (ℓ+N+1)) f →
      let z i := planeNVBSelectedGraphPointInternal (M i).val.time (M i).val.spatial (k.val-2) p x (hxM i) f
      let η := (M ℓ).val.measuredEstimatorInternal P.time (k.val-2)
        (planeNVBComparison_timeRefinement_internal P k Cg Cr (M ℓ)) p x (hxM ℓ) f hf
      (∑ i∈Finset.Ico ℓ (ℓ+N+1),‖z (i+1)-z i‖^2) ≤ c N*η^2 := by
  obtain ⟨c,hc,hlim,hwindow⟩ := planeNVBPhysicalQuasiOrthogonality_window_internal
    (a:=a) p k Cg Cr γ.val γ.property
  let A := 2*R.val^2*(1+K.val)^2+1
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨fun N => A*c N,fun N => mul_pos hA (hc N),?_,?_⟩
  · simpa only [mul_div_assoc,mul_zero] using hlim.const_mul A
  intro P x hx f hf M ℓ N I hxM hnest hstab hrel hbest z η
  let d i := (planeNVBSelectedAlternateGalerkin_internal (M i).val.time (M i).val.spatial
    (k.val-2) p x (hxM i) f).choose
  have reach := hnest ℓ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩) (ℓ+N+1)
    (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩) (by omega)
  have hgraph := planeNVBNestedGraphEndpoint_le_estimator_internal P p k Cg Cr R K
    (M ℓ) (M (ℓ+N+1)) reach x hx f hf hrel hbest
  have hdata := planeNVBProjectedData_endpoint_le_estimator_internal (M ℓ).val (M (ℓ+N+1)).val
    P.time p k (planeNVBComparison_timeRefinement_internal P k Cg Cr (M ℓ)) reach x (hxM ℓ) f hf
  calc
    _ ≤ c N*(‖z (ℓ+N+1)-z ℓ‖^2+‖d (ℓ+N+1)-d ℓ‖^2) := hwindow P x hx f M ℓ N hnest hstab
    _ ≤ c N*(2*R.val^2*(1+K.val)^2*η^2+η^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hgraph hdata) (hc N).le
    _ = A*c N*η^2 := by dsimp only [A]; ring

end SpaceTimeOptimality.Optimality
