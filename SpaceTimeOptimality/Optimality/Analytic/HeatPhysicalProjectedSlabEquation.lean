module
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNode
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivative
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlab
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Gradient
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ModuleInstance

/-! The physical right-Radau slab equation for the true projected global load. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (s : Fin I.slabCount) (j : ℕ)

/-- A degree-(j+2) polynomial carries the prescribed incoming value, takes
values in the active space, and belongs to the reduced space at the outgoing
node. The forcing is the true temporal projection of the global load. -/
def HeatPhysicalProjectedSlabEquationInternal
    (S D : Submodule ℝ (SpatialH10 n Ω)) (x : SpatialH10 n Ω)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (P : PolynomialModule ℝ (SpatialH10 n Ω)) : Prop :=
  let r := I.rightRadauNode s j
  let g := (heatTemporalProjectLoadOnSlab n Ω T I (j+2) f s).val
  (∀ m, j+2 < m → P.coeff m = 0) ∧ PolynomialModule.eval (I.cut s.castSucc) P = x ∧
  (∀ t ∈ I.slab s, PolynomialModule.eval t P ∈ S) ∧ PolynomialModule.eval (I.cut s.succ) P ∈ D ∧
  ∀ l (v : SpatialH10 n Ω), v ∈ (if l = Fin.last (j+1) then D else S) →
    inner ℝ (PolynomialModule.eval (r l) (heatPolynomialModuleDerivativeInternal P)).value.val v.value.val +
      inner ℝ (SpatialH10.gradient n Ω (PolynomialModule.eval (r l) P)) (SpatialH10.gradient n Ω v) =
      inner ℝ (PolynomialModule.eval (r l) g) v.value.val

end SpaceTimeOptimality.Optimality
