module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelMarkedOutputRecurrenceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFEInverseMassGraphInternal

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A common coefficient for all two-to-one graded successors, independent
of the domain, load, initial value, mesh, selected marks and level. -/
noncomputable def oneDimGradedEstimatorPerturbationConstantInternal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (CrCFL : {c : ℝ // 0<c})
    (θ : {r : ℝ // 0<r ∧ r≤1}) : ℝ :=
  (1+4/θ.val) * (4*(k.val:ℝ)/(2*(k.val:ℝ)-1) +
    2*(2*(heatTemporalInverseSquaredConstantInternal (p.val-1)+12*(p.val:ℝ)^2) +
      CrCFL.val*max 1 (heatTemporalInverseSquaredConstantInternal k.val)))

/-- The positive-level squared estimator recurrence with a structural
coefficient on every genuinely graded output of every legal marking. -/
theorem oneDimModel_markedOutput_graded_energy_recurrence_internal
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
    (hout : Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val)
    (hgrade : ∀ i, (U.val.spatial i).IsTwoToOneGraded) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let η := fun A => oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP A load u₀ hload
    let sol := fun A => oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP A load u₀
    let a := (1+θ.val/4)*(1-θ.val/2)
    0 < a ∧ a < 1 ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
        e.val.val = (sol U).val.val-(sol Q).val.val ∧
        (η U)^2 ≤ a*(η Q)^2 + oneDimGradedEstimatorPerturbationConstantInternal p k CrCFL θ *
            heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
              (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro η sol a
  obtain ⟨ha,ha',href,hne,e,he,h⟩ := oneDimModel_markedOutput_graph_recurrence_internal domain roots tEnd p k
    Cgrad CrCFL P hP Q load u₀ hload θ M hpos hm U hout
  refine ⟨ha,ha',href,hne,e,he,?_⟩
  let c := 4*(k.val:ℝ)/(2*(k.val:ℝ)-1)
  let S := 2*(2*(heatTemporalInverseSquaredConstantInternal (p.val-1)+12*(p.val:ℝ)^2) +
    CrCFL.val*max 1 (heatTemporalInverseSquaredConstantInternal k.val))
  have hx := oneDimRadauTrial_spatialSq_le_graph_graded_internal U.val U.property.2 hgrade p k e
  have hw : 0 ≤ 1+4/θ.val := add_nonneg zero_le_one (div_nonneg (by norm_num) θ.property.1.le)
  apply h.trans
  change _ ≤ a*(η Q)^2 + ((1+4/θ.val)*(c+S))*_
  rw [mul_assoc (1+4/θ.val) (c+S) _, add_mul c S _]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) hw)

end SpaceTimeOptimality.Optimality
