module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimUniformCitedGalerkinDistanceInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedSpatialRefinementInternal

/-! The raw volume residual term and solution difference used in the
one-dimensional spatial comparison with the priced search. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- Raw physical volume residual weighted by squared cell length. -/
noncomputable def oneDimPrismWeightedResidualSqInternal (Q : OneDimSpaceTimeMesh domain roots T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (v : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (s : Q.PrismTag) : ℝ :=
  let c := Q.cellAtPrismTagInternal s
  (c.val.right-c.val.left)^2 * ‖oneDimRadauPrismResidualInternal domain roots T Q p k v s.1 c f‖^2

/-- The cell volume term is a sub-sum of the full nonnegative
four-term spatial indicator. -/
theorem oneDimPrismWeightedResidualSq_le_indicator_internal (Q : OneDimSpaceTimeMesh domain roots T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (v : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (s : Q.PrismTag) :
    oneDimPrismWeightedResidualSqInternal Q p k v f s ≤
      (oneDimRadauSpatialIndicatorSqInternal domain roots T Q p k v s.1 (Q.cellAtPrismTagInternal s) f).val := by
  let c := Q.cellAtPrismTagInternal s
  rw [oneDimRadauSpatialIndicatorSqInternal_eq]
  simp only [SpatialInterval.oneDimClosedCell_volume_toReal,oneDimPrismWeightedResidualSqInternal]
  have hpos : 0≤c.val.right-c.val.left := sub_nonneg.mpr c.val.left_lt_right.le
  have hle := Q.length_le_reducedCellInternal s.1 c
  apply le_add_of_le_of_nonneg
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hpos hle 2)) (sq_nonneg _))
  · exact Finset.sum_nonneg fun _ _ => add_nonneg (mul_nonneg hpos (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))

variable (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
  (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)

local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- All raw weighted cell residuals of the actual Galerkin solution
are bounded by its squared pooled estimator. -/
theorem oneDimSelected_weightedResidualSum_le_estimator_internal (Q : Mesh)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (u₀ : SpatialL2 n₁ Ω)
    (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f) :
    let s := oneDimRadauSolution domain roots T p k Cg Cr P hP Q f u₀
    (∑ q : Q.val.PrismTag, oneDimPrismWeightedResidualSqInternal Q.val p k s f q) ≤
      (oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP Q f u₀ hf)^2 := by
  intro s
  let η := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP Q f u₀ hf
  calc
    _ ≤ ∑ q : Q.val.PrismTag, (η (.inr q)).val := Finset.sum_le_sum fun q _ =>
      oneDimPrismWeightedResidualSq_le_indicator_internal Q.val p k s f q
    _ ≤ (∑ i : Fin Q.val.time.slabCount, (η (.inl i)).val)+∑ q : Q.val.PrismTag, (η (.inr q)).val :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (η (.inl i)).property)
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact (oneDimRadauModelEstimatorInternal_sq domain roots T p k Cg Cr P hP Q f u₀ hf).symm

/-- The entire analytic right side of the spatial comparison estimate
in the priced-search proof, on its two eligible, potentially nonnested
meshes. The constant is uniform in their data and sizes. -/
theorem oneDimUniformCited_priceComparisonResidual_internal (hr : OneDimUniformCitedReliabilityInternal p k) :
    ∃ C : {a : ℝ // 0<a}, ∀ (Cstb : {c : ℝ // 0<c}) (F Q : Mesh),
      OneDimUniformCitedUsedProjectorsInternal p Cstb F.val →
      OneDimUniformCitedUsedProjectorsInternal p Cstb Q.val →
      ∀ (u₀ : SpatialH10 n₁ Ω) (_h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f),
        let s (M : Mesh) := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
        let η (M : Mesh) := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
        ‖(s F).val.val-(s Q).val.val‖^2 + (∑ q : Q.val.PrismTag, oneDimPrismWeightedResidualSqInternal Q.val p k (s Q) f q)
          ≤ C.val*(η F+η Q)^2 := by
  obtain ⟨R,hR⟩ := oneDimUniformCited_spatialGalerkinDistance_internal P p k Cg Cr hP hr
  refine ⟨⟨R.val^2+1,add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one⟩,?_⟩
  intro Cstb F Q hPF hPQ u₀ h₀ f hf s η
  have hg := hR Cstb F Q hPF hPQ u₀ h₀ f hf
  have hs := pow_le_pow_left₀ (norm_nonneg _) hg 2
  change ‖(s F).val.val-(s Q).val.val‖^2≤(R.val*(η F+η Q))^2 at hs
  rw [mul_pow] at hs
  have hη (M : Mesh) : 0≤η M := Real.sqrt_nonneg _
  have hle := pow_le_pow_left₀ (hη Q) (le_add_of_nonneg_left (hη F)) 2
  have hv := (oneDimSelected_weightedResidualSum_le_estimator_internal P p k Cg Cr hP Q f u₀.value.val hf).trans hle
  exact (add_le_add hs hv).trans_eq (by change _=(R.val^2+1)*(η F+η Q)^2; ring)

end SpaceTimeOptimality.Optimality
