module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimGradedNestedReductionWindowInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointQuasiBestInternal

/-! Physical interval A3 and the finite graded reduction bound with quasi-best
approximation derived from the same augmented stability estimate. -/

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

/-- Actual interval A3 from the augmented discrete stability estimate and
reliability on the starting mesh. The polynomial-adjoint argument supplies
quasi-best approximation at the last mesh with a data-independent constant. -/
theorem oneDimPhysicalQuasiOrthogonality_of_augmented_reliability_internal
    (γ R : ℝ) (hγ : 0<γ) (hR : 0≤R) :
    ∃ c : ℕ → ℝ, (∀ N,0<c N) ∧ Tendsto (fun N : ℕ => c N/(N:ℝ)) atTop (𝓝 0) ∧
    ∀ (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
      (u : HeatAmbientXFTCIntersection n₁ Ω T) (_hu : OneDimExactWeakHeatSolutionInternal f u₀.value.val u)
      (M : ℕ → Mesh) (ℓ N : ℕ),
      let I := Finset.Icc ℓ (ℓ+N+1)
      (∀ i∈I, ∀ j∈I, i≤j → (M i).val.Reachable k (M j).val) →
      (∀ i∈I, OneDimAugmentedRadauInfSupInternal (M i).val p k γ) →
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R (M ℓ) u₀ f hf →
      let z i := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP (M i) f u₀.value.val
      let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP (M ℓ) f u₀.value.val hf
      (∑ i ∈ Finset.Ico ℓ (ℓ+N+1), ‖z (i+1)-z i‖^2) ≤ c N*η^2 := by
  let K := 1+2*heatRadauAdjointOperatorBoundInternal (k.val-2)/γ
  have hK : 0≤K := add_nonneg zero_le_one (div_nonneg
    (mul_nonneg zero_le_two (heatRadauAdjointOperatorBoundInternal_pos _).le) hγ.le)
  obtain ⟨c,hc,hlim,h⟩ := oneDimPhysicalQuasiOrthogonality_estimator_internal P p k Cg Cr hP γ R K hγ hR hK
  refine ⟨c,hc,hlim,?_⟩
  intro u₀ h₀ f hf u hu M ℓ N I hnest hstab hrel
  apply h u₀ h₀ f hf u hu M ℓ N hnest hstab hrel
  exact oneDimRadauPolynomialAdjoint_quasiBest_internal (p:=p) (k:=k) (P:=P) (Cg:=Cg) (Cr:=Cr)
    hP (M (ℓ+N+1)) γ hγ (hstab _ (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)) u₀ f

/-- One length bounds every positive measured nested prefix with graded
successors, for every bulk marking and output. Only levels within this
prefix need the stated properties. The starting mesh may be ungraded. -/
theorem oneDimGradedNestedReduction_of_augmented_reliability_internal
    (γ R : ℝ) (hγ : 0 < γ) (hR : 0 ≤ R)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (rate : {r : ℝ // 0 < r ∧ r < 1}) :
    ∃ L : ℕ, 0 < L ∧
    ∀ (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
      (u : HeatAmbientXFTCIntersection n₁ Ω T) (_hu : OneDimExactWeakHeatSolutionInternal f u₀.value.val u)
      (M : ℕ → Mesh),
      let η i := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP (M i) f u₀.value.val hf
      let ηloc i := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP (M i) f u₀.value.val hf
      (∀ i < L, 0 < η i ∧ ∃ S : Finset (M i).val.BulkTag,
        (M i).val.IsBulkMarking (fun j => (ηloc i (.inl j)).val) (fun q => (ηloc i (.inr q)).val) θ.val S ∧
        (M i).val.IsNestedMarkedOutputInternal k Cg Cr S.toLeft S.toRight (M (i+1)).val ∧
        ∀ j, ((M (i+1)).val.spatial j).IsTwoToOneGraded) →
      (∀ i ≤ L, OneDimAugmentedRadauInfSupInternal (M i).val p k γ) →
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R (M 0) u₀ f hf →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ η i ≤ rate.val*η 0 := by
  let K := 1+2*heatRadauAdjointOperatorBoundInternal (k.val-2)/γ
  have hK : 0≤K := add_nonneg zero_le_one (div_nonneg
    (mul_nonneg zero_le_two (heatRadauAdjointOperatorBoundInternal_pos _).le) hγ.le)
  obtain ⟨L,hL,h⟩ := oneDimGradedNestedReduction_window_internal P p k Cg Cr hP γ R K hγ hR hK θ rate
  refine ⟨L,hL,?_⟩
  intro u₀ h₀ f hf u hu M η ηloc hstep hstab hrel
  apply h u₀ h₀ f hf u hu M hstep hstab hrel
  exact oneDimRadauPolynomialAdjoint_quasiBest_internal (p:=p) (k:=k) (P:=P) (Cg:=Cg) (Cr:=Cr)
    hP (M L) γ hγ (hstab L le_rfl) u₀ f

end SpaceTimeOptimality.Optimality
