module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialReductionWindowInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimResolvedReliableReductionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimUniformCitedEstimatesInternal

/-! Uniform reduction for every actual admissible interval prefix using the
source-scoped augmented, reliability and spatial estimates at the projection
sites used by the algorithm. -/

public section

open Set MeasureTheory Filter Topology

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : Subtype (fun m : ℕ => 0 < m)} {T : Subtype (fun t : ℝ => 0 < t)}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- For every positive initial level, any allowed bulk set and all actual
successors, a bounded prefix reaches the specified reduction. The conclusion
also covers a prefix that attains zero before its nominal end. -/
theorem oneDimUniformCited_nestedReduction_internal
    (Λ1 Λ2 : ℝ) (hx : OneDimCitedSpatialEligibleEstimatesInternal p k Cr Λ1 Λ2)
    (Cstb : {c : ℝ // 0<c}) (ha : OneDimUniformCitedAugmentedInternal p k Cstb Cg Cr)
    (hr : OneDimUniformCitedReliabilityInternal p k)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (rate : {r : ℝ // 0 < r ∧ r < 1}) :
    ∃ L : ℕ, 0 < L ∧
    ∀ (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
      (M : ℕ → Mesh),
      let η i := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP (M i) f u₀.value.val hf
      let ηloc i := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP (M i) f u₀.value.val hf
      0 < η 0 → (∀ i < L, 0 < η i → ∃ S : Finset (M i).val.BulkTag,
        (M i).val.IsBulkMarking (fun j => (ηloc i (.inl j)).val) (fun q => (ηloc i (.inr q)).val) θ.val S ∧
        (M i).val.IsNestedMarkedOutputInternal k Cg Cr S.toLeft S.toRight (M (i+1)).val) →
      (∀ i≤L, OneDimUniformCitedUsedProjectorsInternal p Cstb (M i).val) →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ η i ≤ rate.val*η 0 := by
  obtain ⟨γ,R,hCR⟩ := oneDimUniformCited_estimates_internal p k Cstb Cg Cr ha hr
  let K := 1+2*heatRadauAdjointOperatorBoundInternal (k.val-2)/γ.val
  have hK : 0≤K := add_nonneg zero_le_one (div_nonneg
    (mul_nonneg zero_le_two (heatRadauAdjointOperatorBoundInternal_pos _).le) γ.property.le)
  obtain ⟨L,hL,h⟩ := oneDimCitedSpatialNestedReduction_window_internal P p k Cg Cr hP
    Λ1 Λ2 hx Cstb γ.val R.val K γ.property R.property.le hK θ rate
  refine ⟨L,hL,?_⟩
  intro u₀ h₀ f hf M η ηloc hstart hstep hproj
  by_cases hall : ∀ i<L,0<η i
  · obtain ⟨u,hu,_⟩ := oneDimResolvedWeakHeatSolution_existsUnique_internal P p u₀ h₀ f
    have hstab i (hi : i≤L) := (hCR P hP (M i) (hproj i hi)).1
    exact h u₀ h₀ f hf u hu M (fun i hi => ⟨hall i hi,hstep i hi (hall i hi)⟩) hproj hstab
      ((hCR P hP (M 0) (hproj 0 (Nat.zero_le L))).2 u₀ f hf)
      (oneDimRadauPolynomialAdjoint_quasiBest_internal (p:=p) (k:=k) (P:=P) (Cg:=Cg) (Cr:=Cr)
        hP (M L) γ.val γ.property (hstab L le_rfl) u₀ f)
  · push_neg at hall
    obtain ⟨i,hi,hz⟩ := hall
    have hn : i≠0 := fun he => by subst i; exact hstart.not_ge hz
    exact ⟨i,by omega,hi.le,hz.trans (mul_nonneg rate.property.1.le hstart.le)⟩

end SpaceTimeOptimality.Optimality
