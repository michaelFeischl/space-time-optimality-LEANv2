module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialRecurrenceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHeatErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalQuasiOrthogonalityEstimatorInternal
public import SpaceTimeOptimality.Optimality.FiniteReductionWindowInternal

/-! Pure proof core for cited spatial A1x/A2x. Only the actual adjacent
levels in the finite prefix carry a pointwise all-patch estimate. A separate
fixed-family citation may supply these callbacks; nothing is asserted here. -/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval}
    {roots : Subtype (fun m : ℕ => 0 < m)}
    {T : Subtype (fun t : ℝ => 0 < t)}
    (P : OneDimSpaceTimeMesh domain roots T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
  (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- The source's physical graph increment for one actual legal output,
conditional only on the two numerical all-patch inequalities for this
same selected solution pair. -/
theorem oneDimCitedSpatialPointwise_solutionIncrement_internal
    (Λ1 Λ2 : ℝ) (hΛ1 : 0 < Λ1) (hΛ2 : 0 < Λ2)
    (Q U : Mesh) (f : Lp (SpatialL2 n₁ Ω) 2 μT)
    (u₀ : SpatialL2 n₁ Ω)
    (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
    (θ : {r : ℝ // 0<r ∧ r≤1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP Q f u₀ hf)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP Q f u₀ hf
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun t => (η (.inr t)).val) θ.val M)
    (hout : Q.val.IsNestedMarkedOutputInternal k Cg Cr M.toLeft M.toRight U.val)
    (hAt : ∀ e : OneDimRadauTrialGlobalLpIntersection domain roots T U.val p k,
      e.val.val =
        (oneDimRadauSolution domain roots T p k Cg Cr P hP U f u₀).val.val -
          (oneDimRadauSolution domain roots T p k Cg Cr P hP Q f u₀).val.val →
      OneDimCitedSpatialAtInternal p k Λ1 Λ2 domain roots T Cg Cr P hP Q U f u₀ e) :
    let η (A : Mesh) := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP A f u₀ hf
    let u (A : Mesh) := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP A f u₀
    Q.val.Reachable k U.val ∧ (η U)^2 ≤
      (1+θ.val/4)*(1-θ.val/2)*(η Q)^2 +
        ((1+4/θ.val)*(4*(k.val:ℝ)/(2*(k.val:ℝ)-1)+Λ1^2+Λ2^2)) *
          ‖u U-u Q‖^2 := by
  intro η u
  obtain ⟨_,_,href,_,e,he,h⟩ := oneDimCitedSpatial_markedOutput_recurrence_internal
    domain roots T p k Cg Cr Λ1 Λ2 hΛ1 hΛ2 P hP Q f u₀ hf θ M hpos hm U hout hAt
  let A (B : Mesh) := oneDimRadauTrialAmbientX_internal domain roots T B.val p k
  let sol (B : Mesh) := oneDimRadauSolution domain roots T p k Cg Cr P hP B f u₀
  have hval (B : Mesh) (w : OneDimRadauTrialGlobalLpIntersection domain roots T B.val p k) :
      (A B w).val.1 = w.val.val :=
    oneDimRadauTrialAmbientX_value_internal domain roots T B.val p k w
  have hdist := heatAmbientGraphPoint_dist_sq_internal n₁ Ω T
    (A U (sol U)) (A Q (sol Q)) (A U e)
    ((hval U e).trans
      (he.trans (congrArg₂ (·-·)
        (hval U (sol U)).symm (hval Q (sol Q)).symm)))
  change ‖u U-u Q‖^2 = _ at hdist
  refine ⟨href,?_⟩
  rw [hdist]
  exact h

/-- One finite length works for every positive measured prefix whose
actual consecutive pairs satisfy the pointwise all-patch spatial bounds.
This contains no global projector-family assertion and is ready for a
separately fixed-family citation provider. -/
theorem oneDimCitedSpatialPointwise_window_internal
    (Λ1 Λ2 : ℝ) (hΛ1 : 0 < Λ1) (hΛ2 : 0 < Λ2)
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
          (M (i+1)).val ∧
        ∀ e : OneDimRadauTrialGlobalLpIntersection domain roots T (M (i+1)).val p k,
          e.val.val =
            (oneDimRadauSolution domain roots T p k Cg Cr P hP (M (i+1)) f u₀.value.val).val.val -
              (oneDimRadauSolution domain roots T p k Cg Cr P hP (M i) f u₀.value.val).val.val →
          OneDimCitedSpatialAtInternal p k Λ1 Λ2 domain roots T Cg Cr P hP
            (M i) (M (i+1)) f u₀.value.val e) →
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
  intro u₀ h₀ f hf u hu M η ηloc htrans hstab hrel hbest
  let z i := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP
    (M i) f u₀.value.val
  let D i := ‖z (i+1)-z i‖
  have step (i) (hi : i ≤ N) :
      (M i).val.Reachable k (M (i+1)).val ∧
      η (i+1)^2 ≤ a*η i^2+B*D i^2 := by
    obtain ⟨hpos,S,hm,hout,hAt⟩ := htrans i (by omega)
    obtain ⟨href,heb⟩ := oneDimCitedSpatialPointwise_solutionIncrement_internal
      P p k Cg Cr hP Λ1 Λ2 hΛ1 hΛ2 (M i) (M (i+1))
        f u₀.value.val hf θ S hpos hm hout hAt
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
