module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- An H₀¹ function agrees almost everywhere on one physical cell with a
polynomial of total coordinate degree at most `p`. -/
noncomputable def heatCellwiseDegreeLE
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (p : {q : ℕ // 1 ≤ q})
    (T : Set (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10 n Ω) : Prop :=
  ∃ q : MvPolynomial (Fin n.val) ℝ,
    q.totalDegree ≤ p.val ∧
    ∀ᵐ x ∂((volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin n.val)))).restrict T),
      (let f : Lp ℝ 2 (volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin n.val)))) := u.value.val;
        f x) =
        MvPolynomial.eval (fun i => x i) q

end SpaceTimeOptimality.Optimality
