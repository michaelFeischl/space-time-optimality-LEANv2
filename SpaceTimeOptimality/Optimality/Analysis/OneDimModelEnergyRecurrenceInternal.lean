module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelGraphRecurrenceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSpatialGraphBoundInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimMeshInverseOperatorBoundInternal

/-! The measured interval estimator after a legal step. The spatial
perturbation constant depends only on the selected mesh and fixed method
parameters. It applies to all trials, data, marked sets and bulk parameters. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A spatial perturbation constant common to every trial on this mesh. -/
noncomputable def oneDimSpatialPerturbationConstantInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (CrCFL : {c : ℝ // 0<c})
    (Q : OneDimSpaceTimeMesh domain roots tEnd) : ℝ :=
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  2*(2*(oneDimSpaceTimeMesh_exists_inverseMassBound_internal Q p).choose+
    CrCFL.val*max 1 (heatTemporalInverseSquaredConstantInternal k.val))

/-- On every admissible fixed mesh its zero-load spatial indicator is bounded
by the three-term continuous graph energy of the actual trial. -/
theorem oneDimRadauTrial_spatialSq_le_mesh_graph_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) {Cgrad : {c : ℝ // 1 ≤ c}}
    {CrCFL : {c : ℝ // 0<c}} (Q : OneDimSpaceTimeMesh domain roots tEnd)
    (hA : Q.IsAdmissible Cgrad CrCFL) (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    (∑ q : Q.PrismTag, oneDimRadauPrismTagSqInternal Q p k u 0 q) ≤
      oneDimSpatialPerturbationConstantInternal p k CrCFL Q *
      heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
        (oneDimRadauTrialAmbientX_internal domain roots tEnd Q p k u) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  have h := (oneDimSpaceTimeMesh_exists_inverseMassBound_internal Q p).choose_spec
  exact oneDimRadauTrial_spatialSq_le_graph_of_inverseMass_internal Q hA p k _ h.1 h.2.1 h.2.2 u

/-- All legal marks and selected successors, with a strict old-estimator factor
and only the ambient energy of the recomputed change in the remainder. -/
theorem oneDimModel_nestedStep_energy_recurrence_internal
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
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun t => (η (.inr t)).val) θ.val M) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let η := fun A => oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP A load u₀ hload
    let sol := fun A => oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP A load u₀
    let a := (1+θ.val/4)*(1-θ.val/2)
    0 < a ∧ a < 1 ∧ ∃ U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P,
      Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
        e.val.val = (sol U).val.val-(sol Q).val.val ∧
        (η U)^2 ≤ a*(η Q)^2 + (1+4/θ.val)*
          ((4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) + oneDimSpatialPerturbationConstantInternal p k CrCFL U.val) *
            heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
              (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro η sol a
  obtain ⟨ha,ha',U,hout,href,hne,e,he,h⟩ := oneDimModel_nestedStep_graph_recurrence_internal
    domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload θ M hpos hm
  refine ⟨ha,ha',U,hout,href,hne,e,he,?_⟩
  have hx := oneDimRadauTrial_spatialSq_le_mesh_graph_internal p k U.val U.property.2 e
  have hw : 0 ≤ 1 + 4/θ.val := add_nonneg zero_le_one (div_nonneg (by norm_num) θ.property.1.le)
  apply h.trans
  rw [mul_assoc (1+4/θ.val) (_ + oneDimSpatialPerturbationConstantInternal p k CrCFL U.val) _,
    add_mul _ (oneDimSpatialPerturbationConstantInternal p k CrCFL U.val) _]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) hw)

end SpaceTimeOptimality.Optimality
