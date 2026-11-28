module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimProjectedDataEndpointInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimModelDataOscillationWitnessInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationInternal

/-! The change in the projected dual load across an entire nested block is
bounded by the actual temporal indicators on its starting mesh. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- For nested endpoints, the full dual projected loads change by at most
the starting estimator. The coefficient is one. -/
theorem oneDimProjectedData_endpoint_le_estimator_internal
    (M N : Mesh) (href : M.val.Reachable k N.val)
    (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f) :
    let d (A : Mesh) := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ A.val A.property.1 f).choose
    let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
    ‖d N-d M‖^2 ≤ η^2 := by
  intro d η
  letI := spatialH10DualRieszInnerInternal n₁ Ω
  letI : CompleteSpace (SpatialH10Dual n₁ Ω) := by unfold SpatialH10Dual; infer_instance
  let Q := M.val.time
  let f₀ i := (spatialGelfandPivotCLMInternal n₁ Ω).compLp (heatRestrictLoadToSlab n₁ Ω T Q f i)
  let indicators := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
  apply (oneDimProjectedData_endpoint_sq_le_internal P p k u₀ h₀ M.val N.val M.property.1 href f).trans
  rw [show η^2 = _ from oneDimRadauModelEstimatorInternal_sq domain roots T p k Cg Cr P hP M f u₀.value.val hf]
  apply le_trans (b := ∑ i, (indicators (.inl i)).val)
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨g,hg,hη⟩ := oneDimRadauModelDataOscillation_witness_internal P p k Cg Cr hP M f u₀.value.val hf i
    let hab := Q.cut_strictMono i.castSucc_lt_succ
    let osc := heatSlabDataOscillationInternal (k.val-2) _ _ hab g
    let time := oneDimRadauModelTimeIndicatorSqInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf i
    change ‖f₀ i-heatHilbertSlabPolynomialProjection_internal k.val _ _ hab (f₀ i)‖^2 ≤ time.val
    have hloc : ‖f₀ i-heatHilbertSlabPolynomialProjection_internal k.val _ _ hab (f₀ i)‖^2 ≤ osc :=
      heatLoadProjection_sq_le_oscillation_internal k (Q.cut i.castSucc) (Q.cut i.succ) hab (f₀ i) g hg
    change osc ≤ time.val at hη
    exact hloc.trans hη
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => (indicators (.inr ⟨i,j⟩)).property)))

end SpaceTimeOptimality.Optimality
