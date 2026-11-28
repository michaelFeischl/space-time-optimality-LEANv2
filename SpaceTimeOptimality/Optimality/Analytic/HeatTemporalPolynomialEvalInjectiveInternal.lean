module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalLp
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Measure.OpenPos
public import SpaceTimeOptimality.Optimality.Semantics.TimePartition

/-!
# Uniqueness of vector-valued temporal polynomials on a positive slab

The degree bound is kept in the source-facing carrier. The identity theorem
below is stronger: it applies to every finite `PolynomialModule` polynomial.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem scalar_eval_equivPolynomial (p : PolynomialModule ℝ ℝ) (t : ℝ) :
    Polynomial.eval t (PolynomialModule.equivPolynomial p) =
      PolynomialModule.eval t p := by
  simp only [Polynomial.eval_eq_sum, PolynomialModule.eval]
  change p.coeff.sum (fun e a => a * t ^ e) =
    p.coeff.sum (fun e a => t ^ e • a)
  simp [smul_eq_mul, mul_comm]

/-- Vector-valued polynomials agreeing throughout a nonempty open real
interval have equal coefficients. Scalar inner-product tests reduce this to
the real polynomial identity theorem. -/
theorem heatTemporalPolynomial_eq_of_eqOn_Ioo_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : PolynomialModule ℝ E) (a b : ℝ) (hab : a < b)
    (h : EqOn (fun t => PolynomialModule.eval t p)
      (fun t => PolynomialModule.eval t q) (Ioo a b)) : p = q := by
  apply PolynomialModule.ext
  ext k
  let x : E := p.coeff k - q.coeff k
  let L : E →ₗ[ℝ] ℝ := (innerSL ℝ x).toLinearMap
  let P : ℝ[X] := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L p)
  let Q : ℝ[X] := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L q)
  have hpq : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite hab).mono
    intro t ht
    change Polynomial.eval t P = Polynomial.eval t Q
    simp only [P, Q, scalar_eval_equivPolynomial]
    rw [show (PolynomialModule.eval t) ((PolynomialModule.map ℝ L) p) =
        L ((PolynomialModule.eval t) p) by
          simpa using (PolynomialModule.eval_map ℝ L p t)]
    rw [show (PolynomialModule.eval t) ((PolynomialModule.map ℝ L) q) =
        L ((PolynomialModule.eval t) q) by
          simpa using (PolynomialModule.eval_map ℝ L q t)]
    exact congrArg L (h ht)
  have hc := congrArg (fun R : ℝ[X] => R.coeff k) hpq
  change L (p.coeff k) = L (q.coeff k) at hc
  have hz : inner ℝ x x = 0 := by
    change L x = 0
    simp only [x, map_sub, sub_eq_zero]
    exact hc
  exact sub_eq_zero.mp ((inner_self_eq_zero).mp hz)

/-- Almost-everywhere equality of continuous vector polynomial evaluations
on the positive open slab already determines every coefficient. -/
theorem heatTemporalPolynomial_eq_of_aeEq_Ioo_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : PolynomialModule ℝ E) (a b : ℝ) (hab : a < b)
    (h : (fun t : ℝ => PolynomialModule.eval t p) =ᵐ[
      volume.restrict (Ioo a b)] (fun t => PolynomialModule.eval t q)) : p = q := by
  apply heatTemporalPolynomial_eq_of_eqOn_Ioo_internal p q a b hab
  exact Measure.eqOn_open_of_ae_eq h isOpen_Ioo
    (heatTemporalPolynomial_eval_continuous_internal p).continuousOn
    (heatTemporalPolynomial_eval_continuous_internal q).continuousOn

/-- Evaluation of degree-`≤j` spatial `L²`-valued polynomials into the
Bochner slab `L²` class is injective on every positive-length slab. -/
theorem HeatTemporalPolynomialLe.evalLp_injective_on_positive_slab_internal
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} {j : ℕ}
    (a b : ℝ) (hab : a < b) :
    Function.Injective (fun p : HeatTemporalPolynomialLe n Ω j => p.evalLp a b) := by
  intro p q hpq
  apply Subtype.ext
  change p.evalLp a b = q.evalLp a b at hpq
  have hAE : (fun t : ℝ => PolynomialModule.eval t p.val) =ᵐ[
      volume.restrict (Ioo a b)]
      (fun t : ℝ => PolynomialModule.eval t q.val) := by
    unfold HeatTemporalPolynomialLe.evalLp at hpq
    exact (MemLp.toLp_eq_toLp_iff
      (heatTemporalPolynomial_eval_memLp_internal p.val a b)
      (heatTemporalPolynomial_eval_memLp_internal q.val a b)).mp hpq
  letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  exact heatTemporalPolynomial_eq_of_aeEq_Ioo_internal p.val q.val a b hab hAE

/-- The injectivity statement applies directly to every actual slab of a
source time partition, using the partition's strict cut ordering. -/
theorem HeatTemporalPolynomialLe.evalLp_injective_on_partition_slab_internal
    {tEnd : {T : ℝ // 0 < T}} (P : TimePartition tEnd)
    (i : Fin P.slabCount)
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} {j : ℕ} :
    Function.Injective (fun p : HeatTemporalPolynomialLe n Ω j =>
      p.evalLp (P.cut i.castSucc) (P.cut i.succ)) :=
  HeatTemporalPolynomialLe.evalLp_injective_on_positive_slab_internal
    (P.cut i.castSucc) (P.cut i.succ)
    (P.cut_strictMono i.castSucc_lt_succ)

end SpaceTimeOptimality.Optimality
