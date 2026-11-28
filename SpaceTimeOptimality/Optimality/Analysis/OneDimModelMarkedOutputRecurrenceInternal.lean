module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelEnergyRecurrenceInternal

/-! Estimates for every physical output satisfying the nested marking rule. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The graph recurrence holds for every allowed marking and every mesh which
realizes its prescribed closed time section, spatial marks, and two floors. -/
theorem oneDimModel_markedOutput_graph_recurrence_internal
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd P load)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun t => (η (.inr t)).val) θ.val M)
    (U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (hout : Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let η := fun A => oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP A load u₀ hload
    let sol := fun A => oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP A load u₀
    let a := (1+θ.val/4)*(1-θ.val/2)
    0 < a ∧ a < 1 ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
        e.val.val = (sol U).val.val-(sol Q).val.val ∧
        (η U)^2 ≤ a*(η Q)^2 + (1+4/θ.val)*
          ((4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
            (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e) +
            ∑ q : U.val.PrismTag, oneDimRadauPrismTagSqInternal U.val p k e 0 q) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro η sol a
  obtain ⟨ha,ha',A,hA,href,hne,he⟩ := oneDimModel_nestedStep_graph_recurrence_internal
    domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload θ M hpos hm
  have hAU : A = U := Subtype.ext ((Q.val.existsUnique_nestedMarkedOutput_internal k Cgrad CrCFL
    M.toLeft M.toRight).unique hA hout)
  subst A
  exact ⟨ha,ha',href,hne,he⟩

/-- Every such output has the physical energy perturbation estimate with its
own fixed-mesh constant. -/
theorem oneDimModel_markedOutput_energy_recurrence_internal
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd P load)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun t => (η (.inr t)).val) θ.val M)
    (U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (hout : Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let η := fun A => oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP A load u₀ hload
    let sol := fun A => oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP A load u₀
    let a := (1+θ.val/4)*(1-θ.val/2)
    0 < a ∧ a < 1 ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
        e.val.val = (sol U).val.val-(sol Q).val.val ∧
        (η U)^2 ≤ a*(η Q)^2 + (1+4/θ.val)*
          ((4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) + oneDimSpatialPerturbationConstantInternal p k CrCFL U.val) *
            heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
              (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro η sol a
  obtain ⟨ha,ha',A,hA,href,hne,he⟩ := oneDimModel_nestedStep_energy_recurrence_internal
    domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload θ M hpos hm
  have hAU : A = U := Subtype.ext ((Q.val.existsUnique_nestedMarkedOutput_internal k Cgrad CrCFL
    M.toLeft M.toRight).unique hA hout)
  subst A
  exact ⟨ha,ha',href,hne,he⟩

end SpaceTimeOptimality.Optimality
