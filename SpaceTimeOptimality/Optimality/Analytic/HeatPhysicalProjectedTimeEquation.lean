module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedSlabEquation

/-! The global physical projected-load right-Radau time equation: one common
family of cut traces, starting at the prescribed initial value, such that every
slab solves its local equation with the incoming trace and its actual outgoing
endpoint value is the next trace. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)

local notation "V" => SpatialH10 n Ω
local notation "H" => SpatialL2 n Ω

/-- A family of physical time polynomials solves the global collocation
equations when one trace at every cut agrees with both adjacent local solves. -/
def HeatPhysicalProjectedTimeEquationInternal (S D : Fin I.slabCount → Submodule ℝ V)
    (x₀ : V) (f : Lp H 2 (volume.restrict (Ioo 0 T.val)))
    (P : Fin I.slabCount → PolynomialModule ℝ V) : Prop :=
  ∃ w : Fin (I.slabCount+1) → V, w 0=x₀ ∧
    ∀ i, HeatPhysicalProjectedSlabEquationInternal n Ω I i j (S i) (D i) (w i.castSucc) f (P i) ∧
      PolynomialModule.eval (I.cut i.succ) (P i) = w i.succ

end SpaceTimeOptimality.Optimality
