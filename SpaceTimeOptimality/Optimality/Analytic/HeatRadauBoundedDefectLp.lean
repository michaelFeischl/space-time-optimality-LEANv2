module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauNodalPolynomial
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNode
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap

/-! The source Radau interpolation defect of degree-bounded vector polynomials. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {tEnd : {t : ℝ // 0 < t}}

/-- The actual Bochner `L²` class of the Radau interpolation defect on one slab.
The degree certificate is intrinsic to the source polynomial carrier. -/
noncomputable def TimePartition.radauSourcePolynomialDefectLpInternal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : TimePartition tEnd) (s : Fin I.slabCount) (j : ℕ)
    (p : {q : PolynomialModule ℝ E // ∀ m, j + 2 < m → q.coeff m = 0}) :
    Lp E 2 (volume.restrict (I.slab s)) :=
  heatPolynomialModule_evalLp_Ioc_internal (I.cut s.castSucc) (I.cut s.succ)
    (I.cut_strictMono s.castSucc_lt_succ)
    (heatRadauNodalPolynomialInternal (I.rightRadauNode s j) •
      PolynomialModule.single ℝ 0 (p.val.coeff (j + 2)))

end SpaceTimeOptimality.Optimality
