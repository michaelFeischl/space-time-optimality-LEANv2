module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauModelEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRestrictLoadToSlabPropertiesInternal

/-! The forcing derivative in a physical temporal indicator is also the
derivative of the actual restricted full-dual load class. -/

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

/-- The data oscillation of the full dual forcing on each actual slab is
a nonnegative summand of the temporal indicator of the selected solution. -/
theorem oneDimRadauModelDataOscillation_witness_internal
    (M : Mesh) (f : Lp (SpatialL2 n₁ Ω) 2 μT) (u₀ : SpatialL2 n₁ Ω)
    (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f) (i : Fin M.val.time.slabCount) :
    letI := spatialH10DualRieszInnerInternal n₁ Ω
    letI : CompleteSpace (SpatialH10Dual n₁ Ω) := by unfold SpatialH10Dual; infer_instance
    let Q := M.val.time
    let f₀ := (spatialGelfandPivotCLMInternal n₁ Ω).compLp (heatRestrictLoadToSlab n₁ Ω T Q f i)
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots T p k Cg Cr P hP M f u₀ hf i
    ∃ g, HasSlabLoadDerivativeInternal (fun t => f₀ t) (Q.cut i.castSucc) (Q.cut i.succ) g ∧
      heatSlabDataOscillationInternal (k.val-2) _ _ (Q.cut_strictMono i.castSucc_lt_succ) g ≤ η.val := by
  letI := spatialH10DualRieszInnerInternal n₁ Ω
  letI : CompleteSpace (SpatialH10Dual n₁ Ω) := by unfold SpatialH10Dual; infer_instance
  intro Q f₀ η
  obtain ⟨d,g,_,⟨F,hF,hrep,hinc⟩,hη⟩ := (oneDimRadauTemporalIndicatorSq_existsUnique_internal
    domain roots T p k Cg Cr P hP M f u₀ ((oneDimLoad_initialSlabRegularity_iff_weak_internal
      domain roots T P f).mpr hf) i).choose_spec.1
  refine ⟨g,⟨F,hF,?_,hinc⟩,?_⟩
  · let J := spatialGelfandPivotCLMInternal n₁ Ω
    filter_upwards [hrep,heatRestrictLoadToSlab_ae n₁ Ω T Q f i,
      J.coeFn_compLp (heatRestrictLoadToSlab n₁ Ω T Q f i)] with t ht hs hc
    exact ht.trans ((congrArg J hs.symm).trans hc.symm)
  · change η.val = ‖d‖^2 + _ at hη
    rw [hη]
    exact le_add_of_nonneg_left (sq_nonneg _)

end SpaceTimeOptimality.Optimality
