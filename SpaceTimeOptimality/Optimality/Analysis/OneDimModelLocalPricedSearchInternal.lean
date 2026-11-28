module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalSearchWeightInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFiniteSearchWeightInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSolution
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPhysicalPricedSearchInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorMesh

/-! The interval coarsening search on one positive candidate interval, initialized
at the prescribed uniform floor and priced using the actual fine Radau solution. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (p : {n : ℕ // 1 ≤ n}) (k : {n : ℕ // 2 ≤ n})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain roots tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
    (F : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀)
    (load : Lp (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,by decide⟩ domain.openDomain)

open Classical in
/-- A physical local search exists at every budget. Every retained run, with
any tie choices, has the manuscript's actual cost, stopping test and leaf sum. -/
theorem oneDimModel_localPricedSearch_internal (gStar : ℕ) (a b : ℝ) (hab : a < b)
    (β : NNReal) (B : ℕ) :
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ F load u₀
    let e := oneDimPhysicalSearchWeightInternal F.val p k u load
    let weight := oneDimFiniteSearchWeightInternal F.val (a,b) e
    let floor := OneDimUniformFloor.mesh domain roots gStar Cgrad CrCFL ⟨b-a,sub_pos.mpr hab⟩
    let run := OneDimForestMesh.PricedRunInternal weight β B floor (fun _ => 0)
    (∃ out, run out) ∧
    ∀ (M : OneDimForestMesh domain roots) (ν : SpatialInterval → NNReal), run (some (M,ν)) →
      floor.Refines M ∧ M.IsTwoToOneGraded ∧ M.cells.length ≤ B ∧
      (∀ T ∈ M.cells, oneDimBinevPriorityInternal ν weight T ≤ β) ∧
      oneDimFiniteSearchLeafSumInternal F.val (a,b) e M =
        ∑ T ∈ M.cells.toFinset, ∑ j ∈ oneDimFiniteSearchWeightSupportInternal F.val (a,b) T, e j T := by
  classical
  intro u e weight floor run
  have hg : floor.IsTwoToOneGraded :=
    oneDimUniformGenerationMesh_isTwoToOneGraded domain roots _
  refine ⟨floor.exists_pricedRunInternal hg (fun _ => 0) weight β B,?_⟩
  intro M ν hr
  obtain ⟨href,hg',hcost,hstop⟩ := OneDimForestMesh.PricedRunInternal.retained_properties_internal hr
  exact ⟨href,hg',hcost,hstop,rfl⟩

end SpaceTimeOptimality.Optimality
