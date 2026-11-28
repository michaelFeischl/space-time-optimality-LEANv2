module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelPricedOverlayInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalTimePricesInternal

/-! A full priced search at a fixed budget. The price and cap apply to genuine
retained nodes and every feasible affordable tiling gives a physical overlay. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

open Classical in
/-- With a positive budget and threshold, every node of an actual time catalog
has an outcome of its physical spatial search. For every choice of these outcomes
and every affordable retained tiling, the neighbor overlay is an admissible
comparison mesh of at most three budgets. All terms of the price are computed
from the fine solution, load and initial datum. -/
theorem oneDimModel_budgetSearch_internal
    (p : {n : ℕ // 1 ≤ n}) (k : {n : ℕ // 2 ≤ n}) (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (F : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      HeatModelLoadHasInitialH1 ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd P.time load)
    (gStar : ℕ) (hbase : ∀ j, (P.spatial j).Refines (oneDimUniformGenerationMesh domain roots gStar))
    (C : Finset (ℝ × ℝ)) (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
    (τ : NNReal) (B : ℕ) (hτ : 0 < τ) (hB : 0 < B) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let datum := spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain u₀
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP F load datum
    let e := oneDimPhysicalSearchWeightInternal F.val p k u load
    let β := τ^2/B
    let outcomes := (ℝ × ℝ) → Option (OneDimForestMesh domain roots × (SpatialInterval → NNReal))
    let valid := fun out : outcomes => ∀ (I : ℝ × ℝ) (hI : I ∈ C),
      OneDimForestMesh.PricedRunInternal (oneDimFiniteSearchWeightInternal F.val I e) β B
        (OneDimUniformFloor.mesh domain roots gStar Cgrad CrCFL ⟨I.2-I.1,sub_pos.mpr (hC.node_left_lt_right_internal I hI)⟩)
        (fun _ => 0) (out I)
    (∃ out, valid out) ∧ ∀ out, valid out →
      let retained := C.filter fun I => (out I).isSome
      let localTime := fun I => (oneDimPracticalTimeNodeInternal hC u.val.val load hload I).2
      let initial := oneDimPracticalInitialPriceInternal hC u.val.val load hload u₀
      let jump := oneDimPracticalInterfacePriceInternal hC u.val.val load hload
      let cost := fun I => (out I).elim 0 (fun r => r.1.cells.length)
      let space := fun I => (out I).elim 0 (fun r => oneDimFiniteSearchLeafSumInternal F.val I e r.1)
      let paths := TimePartition.retainedTilings (tEnd := tEnd) retained Cgrad
      let price := fun S : TimePartition tEnd => S.tilingPrice initial localTime space jump cost β
      let best := ⨅ S : paths, (price S.val : ENNReal)
      ((paths = ∅ ∧ best = ⊤) ∨ (∃ S ∈ paths, best = (price S : ENNReal) ∧ ∀ Q ∈ paths, price S ≤ price Q)) ∧
      ∀ S ∈ paths, price S ≤ τ^2 →
        ∃ (M : OneDimSpaceTimeMesh domain roots tEnd)
          (U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P),
          M.time = S ∧
          (∀ i : Fin M.time.slabCount, ∃ ν, out (M.time.cut i.castSucc,M.time.cut i.succ) = some (M.spatial i,ν)) ∧
          U.val = M.neighborOverlayInternal ∧ U.val.prismCount ≤ 3*B := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro datum u e β outcomes valid
  constructor
  · have ex (I : ℝ × ℝ) (hi : I ∈ C) :=
      (OneDimUniformFloor.mesh domain roots gStar Cgrad CrCFL ⟨I.2-I.1,sub_pos.mpr (hC.node_left_lt_right_internal I hi)⟩).exists_pricedRunInternal
        (oneDimUniformGenerationMesh_isTwoToOneGraded domain roots _) (fun _ => 0) (oneDimFiniteSearchWeightInternal F.val I e) β B
    exact ⟨fun I => if hi : I ∈ C then (ex I hi).choose else none, fun I hi => by
      simpa only [dif_pos hi] using (ex I hi).choose_spec⟩
  · intro out hr ret localTime initial jump cost space paths price best
    refine ⟨TimePartition.retainedTilingPrice_minimum ret Cgrad initial localTime space jump cost β,?_⟩
    intro S hs hprice
    let key := fun i : Fin S.slabCount => (S.cut i.castSucc,S.cut i.succ)
    have hI (i) : key i ∈ C ∧ (out (key i)).isSome := Finset.mem_filter.mp (hs.2 i)
    let pair := fun i => (out (key i)).get (hI i).2
    let M : OneDimSpaceTimeMesh domain roots tEnd := ⟨S,fun i => (pair i).1⟩
    let ν := fun i => (pair i).2
    have hout (i) : out (key i) = some (M.spatial i,ν i) := (Option.some_get (hI i).2).symm
    obtain ⟨U,hU,hbudget⟩ := oneDimModel_pricedOverlay_internal p k Cgrad CrCFL P hP F load datum gStar hbase M C hC hs.1
      (fun i => (hI i).1) out ν hout τ B hτ hB (fun i => hr (key i) (hI i).1) initial localTime jump hprice
    exact ⟨M,U,rfl,fun i => ⟨ν i,hout i⟩,hU,hbudget⟩

end SpaceTimeOptimality.Optimality
