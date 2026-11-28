module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelBudgetSearchInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauModelEstimatorInternal

/-! The source's fixed-budget shortest-path and estimator decision, for every
local-search and shortest-path tie. This makes no eventual-termination claim. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

/-- At any positive budget, each complete local-search choice admits the exact
three source branches. Every minimizing path is classified. An affordable path
is overlaid, solved, and tested with its own estimator; failure doubles the
budget, while success returns that actual admissible overlay. -/
theorem oneDimModel_budgetDecision_internal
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
      (paths = ∅ ∧ best = ⊤ ∧
        ∃ decision : (OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P) ⊕ ℕ,
          decision = Sum.inr (2*B)) ∨
        ((∃ S ∈ paths, best = (price S : ENNReal) ∧ ∀ Q ∈ paths, price S ≤ price Q) ∧
          ∀ S ∈ paths, best = (price S : ENNReal) →
            (τ^2 < price S ∧
              ∃ decision : (OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P) ⊕ ℕ,
                decision = Sum.inr (2*B)) ∨
            ∃ (M : OneDimSpaceTimeMesh domain roots tEnd)
              (U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P),
              price S ≤ τ^2 ∧ M.time = S ∧
              (∀ i : Fin M.time.slabCount, ∃ ν,
                out (M.time.cut i.castSucc,M.time.cut i.succ) = some (M.spatial i,ν)) ∧
              U.val = M.neighborOverlayInternal ∧ U.val.prismCount ≤ 3*B ∧
              let η := oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL
                P hP U load datum hload
              ∃ decision : (OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P) ⊕ ℕ,
                (decision = Sum.inl U ∧ η ≤ (τ : ℝ)) ∨
                (decision = Sum.inr (2*B) ∧ (τ : ℝ) < η)) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro datum u e β outcomes valid
  obtain ⟨hex, hall⟩ := oneDimModel_budgetSearch_internal p k Cgrad CrCFL P hP F load u₀ hload gStar hbase C hC τ B hτ hB
  refine ⟨hex, ?_⟩
  intro out hvalid retained localTime initial jump cost space paths price best
  obtain ⟨hmin, hoverlay⟩ := hall out hvalid
  rcases hmin with hempty | hmin
  · exact Or.inl ⟨hempty.1,hempty.2,Sum.inr (2*B),rfl⟩
  · right
    refine ⟨hmin, ?_⟩
    intro S hS hbest
    by_cases hprice : price S ≤ τ^2
    · obtain ⟨M,U,hS',hstore,hU,hcount⟩ := hoverlay S hS hprice
      refine Or.inr ⟨M,U,hprice,hS',hstore,hU,hcount,?_⟩
      let η := oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP U load datum hload
      by_cases hη : η ≤ (τ : ℝ)
      · exact ⟨Sum.inl U,Or.inl ⟨rfl,hη⟩⟩
      · exact ⟨Sum.inr (2*B),Or.inr ⟨rfl,lt_of_not_ge hη⟩⟩
    · exact Or.inl ⟨lt_of_not_ge hprice,Sum.inr (2*B),rfl⟩

end SpaceTimeOptimality.Optimality
