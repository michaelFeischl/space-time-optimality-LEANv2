module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakDerivativeUniquenessBridge
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphCarrier

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Each member of the genuine weak time graph has exactly one dual-valued
distributional derivative. -/
theorem heatWeakTimeGraphInternal_existsUnique_derivative
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    ∃! du : HeatTimeL2VDual n Ω tEnd,
      HasHeatWeakTimeDerivativeInternal n Ω tEnd u.val du := by
  obtain ⟨du, hdu⟩ := u.property
  exact ⟨du, hdu, fun dv hdv =>
    hasHeatWeakTimeDerivativeInternal_unique n Ω tEnd u.val dv du hdv hdu⟩

/-- The derivative of a graph member is selected from its proved unique
existence; no choice is made for a function outside the graph carrier. -/
noncomputable def heatWeakTimeGraphDerivativeInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    HeatTimeL2VDual n Ω tEnd :=
  Classical.choose (heatWeakTimeGraphInternal_existsUnique_derivative n Ω tEnd u)

/-- Complete characterization of the selected derivative by the original
distributional relation, on the whole graph carrier. -/
theorem heatWeakTimeGraphInternal_hasDerivative_iff
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd)
    (du : HeatTimeL2VDual n Ω tEnd) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd u.val du ↔
      du = heatWeakTimeGraphDerivativeInternal n Ω tEnd u := by
  constructor
  · intro hdu
    exact (Classical.choose_spec
      (heatWeakTimeGraphInternal_existsUnique_derivative n Ω tEnd u)).2 du hdu
  · intro hdu
    subst du
    exact (Classical.choose_spec
      (heatWeakTimeGraphInternal_existsUnique_derivative n Ω tEnd u)).1

end SpaceTimeOptimality.Optimality
