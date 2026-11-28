module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalLpInternal

/-!
# Temporal polynomial evaluation as a Bochner L² slab class
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality
namespace HeatTemporalPolynomialLe

/-- Evaluate a degree-`≤j` spatial `L²`-valued polynomial as its canonical
Bochner `L²` class on the open interior of a finite slab. This operation
does not evaluate an arbitrary `Lp` representative at Radau nodes. -/
noncomputable def evalLp
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} {j : ℕ}
    (p : HeatTemporalPolynomialLe n Ω j) (a b : ℝ) :
    Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b)) :=
  (heatTemporalPolynomial_eval_memLp_internal p.val a b).toLp
    (fun t : ℝ => PolynomialModule.eval t p.val)

end HeatTemporalPolynomialLe
end SpaceTimeOptimality.Optimality
