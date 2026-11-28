module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialSolutionIncrementInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalQuasiOrthogonalityEstimatorInternal
public import SpaceTimeOptimality.Optimality.FiniteReductionWindowInternal

/-! A mesh-uniform finite reduction window for every positive legal
one-dimensional prefix, conditional on the exact cited spatial A1x/A2x
propositions and the existing source-scoped A3/reliability inputs. -/

public section

open Set MeasureTheory Filter Topology

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval}
    {roots : Subtype (fun m : ℕ => 0 < m)}
    {T : Subtype (fun t : ℝ => 0 < t)}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
  (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

theorem oneDimCitedSpatialNestedReduction_window_internal
    (Λ1 Λ2 : ℝ)
    (hCited : OneDimCitedSpatialEligibleEstimatesInternal p k Cr Λ1 Λ2)
    (Cstb : {c : ℝ // 0 < c})
    (γ R K : ℝ) (hγ : 0 < γ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1})
    (rate : {r : ℝ // 0 < r ∧ r < 1}) :
    ∃ L : ℕ, 0 < L ∧
    ∀ (u₀ : SpatialH10 n₁ Ω)
      (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p
        (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT)
      (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
      (u : HeatAmbientXFTCIntersection n₁ Ω T)
      (_hu : OneDimExactWeakHeatSolutionInternal f u₀.value.val u)
      (M : ℕ → Mesh),
      let η i := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP
        (M i) f u₀.value.val hf
      let ηloc i := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k
        Cg Cr P hP (M i) f u₀.value.val hf
      (∀ i < L, 0 < η i ∧ ∃ S : Finset (M i).val.BulkTag,
        (M i).val.IsBulkMarking (fun j => (ηloc i (.inl j)).val)
          (fun q => (ηloc i (.inr q)).val) θ.val S ∧
        (M i).val.IsNestedMarkedOutputInternal k Cg Cr S.toLeft S.toRight
          (M (i+1)).val) →
      (∀ i ≤ L, OneDimUniformCitedUsedProjectorsInternal p Cstb (M i).val) →
      (∀ i ≤ L, OneDimAugmentedRadauInfSupInternal (M i).val p k γ) →
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R (M 0) u₀ f hf →
      OneDimCitedQuasiBestAtInternal P p k Cg Cr hP K (M L) u₀ f →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ η i ≤ rate.val * η 0 := by
  let a := (1+θ.val/4)*(1-θ.val/2)
  let B := max 0 ((1+4/θ.val)*
    (4*(k.val:ℝ)/(2*(k.val:ℝ)-1)+Λ1^2+Λ2^2))
  have ha := oneDimModel_bulkRecurrenceCoefficient_internal
    θ.val θ.property.1 θ.property.2
  obtain ⟨c,_,hlim,hA⟩ := oneDimPhysicalQuasiOrthogonality_estimator_internal
    P p k Cg Cr hP γ R K hγ hR hK
  obtain ⟨N,hL⟩ := exists_uniform_finite_reduction_window_of_sublinear
    a B rate.val ha.1.le ha.2 (le_max_left _ _) rate.property.1 c hlim
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  intro u₀ h₀ f hf u hu M η ηloc htrans hproj hstab hrel hbest
  let z i := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP
    (M i) f u₀.value.val
  let D i := ‖z (i+1)-z i‖
  have step (i) (hi : i ≤ N) :
      (M i).val.Reachable k (M (i+1)).val ∧
      η (i+1)^2 ≤ a*η i^2+B*D i^2 := by
    obtain ⟨hpos,S,hm,hout⟩ := htrans i (by omega)
    obtain ⟨href,heb⟩ := oneDimCitedSpatialSolutionIncrement_recurrence_internal
      P p k Cg Cr hP Λ1 Λ2 hCited Cstb (M i) (M (i+1))
        f u₀ h₀ hf θ S hpos hm hout (hproj i (by omega))
          (hproj (i+1) (by omega))
    exact ⟨href,heb.trans
      (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))⟩
  have nest (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N+1) :
      (M i).val.Reachable k (M j).val := by
    induction j,hij using Nat.le_induction with
    | base => exact Relation.ReflTransGen.refl
    | succ j hj' ih => exact (ih (by omega)).trans (step j (by omega)).1
  have block := hA u₀ h₀ f hf u hu M 0 N
    (fun i _ j hj hij => nest i j hij
      (by simpa only [Nat.zero_add] using (Finset.mem_Icc.mp hj).2))
    (fun i hi => hstab i
      (by simpa only [Nat.zero_add] using (Finset.mem_Icc.mp hi).2))
      hrel (by simpa only [Nat.zero_add] using hbest)
  apply hL η D (fun i _ => Real.sqrt_nonneg _) (fun i hi => (step i hi).2)
  simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using block

end SpaceTimeOptimality.Optimality
