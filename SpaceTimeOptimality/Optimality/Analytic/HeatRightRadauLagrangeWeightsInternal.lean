module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrderedInteriorRootsInternal
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolatory weights for distinct scalar nodes

The weights are integrals of the actual Lagrange basis polynomials. This
generic component proves exactness through the interpolation degree; the
additional Radau orthogonality raises the degree in a later module.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_lagrange_weights_exact_internal
    {k : ℕ} (r : Fin k → ℝ) (hinj : Function.Injective r) :
    ∃ ω : Fin k → ℝ,
      ∀ q : ℝ[X], q.degree < (k : WithBot ℕ) →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
          ∑ i : Fin k, ω i * q.eval (r i) := by
  classical
  let ω : Fin k → ℝ := fun i =>
    ∫ t : ℝ, (Lagrange.basis Finset.univ r i).eval t
      ∂(volume.restrict (Ioo 0 1))
  refine ⟨ω, ?_⟩
  intro q hdegree
  have hInjOn : Set.InjOn r (Finset.univ : Finset (Fin k)) :=
    hinj.injOn
  have hInterp : q = Lagrange.interpolate Finset.univ r (fun i => q.eval (r i)) :=
    Lagrange.eq_interpolate hInjOn (by simpa using hdegree)
  have hPoint (t : ℝ) : q.eval t =
      ∑ i : Fin k, q.eval (r i) * (Lagrange.basis Finset.univ r i).eval t := by
    conv_lhs => rw [hInterp]
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  have hInt (i : Fin k) :
      Integrable (fun t : ℝ => q.eval (r i) *
        (Lagrange.basis Finset.univ r i).eval t)
        (volume.restrict (Ioo 0 1)) := by
    have hc : Continuous (fun t : ℝ => q.eval (r i) *
        (Lagrange.basis Finset.univ r i).eval t) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  calc
    (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
        ∫ t : ℝ, (∑ i : Fin k,
          q.eval (r i) * (Lagrange.basis Finset.univ r i).eval t)
          ∂(volume.restrict (Ioo 0 1)) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hPoint
    _ = ∑ i : Fin k, ∫ t : ℝ,
          q.eval (r i) * (Lagrange.basis Finset.univ r i).eval t
          ∂(volume.restrict (Ioo 0 1)) := by
            rw [integral_finsetSum Finset.univ (fun i _ => hInt i)]
    _ = ∑ i : Fin k, ω i * q.eval (r i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
      change q.eval (r i) * ω i = ω i * q.eval (r i)
      ring

end SpaceTimeOptimality.Optimality
