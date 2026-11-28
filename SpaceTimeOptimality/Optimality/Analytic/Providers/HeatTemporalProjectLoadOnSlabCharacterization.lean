module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlab

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

/-- The chosen actual-slab load polynomial is exactly the unique degree-`≤j`
polynomial whose L² residual is orthogonal to every degree-`≤j` test. -/
theorem heatTemporalProjectLoadOnSlab_iff
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (j : ℕ)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (i : Fin P.slabCount) (p : HeatTemporalPolynomialLe n Ω j) :
    letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
      unfold SpatialL2
      infer_instance
    (∀ q : HeatTemporalPolynomialLe n Ω j,
      inner ℝ
        (heatRestrictLoadToSlab n Ω tEnd P f i -
          p.evalLp (P.cut i.castSucc) (P.cut i.succ))
        (q.evalLp (P.cut i.castSucc) (P.cut i.succ)) = 0) ↔
      p = heatTemporalProjectLoadOnSlab n Ω tEnd P j f i := by
  let h := heatTemporalProjectLoadOnSlab_existsUnique n Ω tEnd P j f i
  have hspec := Classical.choose_spec h
  constructor
  · intro ho
    exact hspec.2 p ho
  · intro heq
    subst p
    exact hspec.1

end SpaceTimeOptimality.Optimality.Provider
