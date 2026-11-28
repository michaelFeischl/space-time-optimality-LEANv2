module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSnocOrderInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauGenericWeightUniqueInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

/-!
# Actual time-partition slabs: affine right-Radau nodes and unique low-degree rule

For every positive slab `(P.cut i.castSucc, P.cut i.succ]`, the normalized
interior roots are affinely transported, the last node is its right cut, and
the unique interpolatory weights scale with the slab length.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem TimePartition.rightRadau_slab_integral_eq_interval_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (q : ℝ[X]) :
    (∫ t : ℝ, q.eval t ∂(volume.restrict (P.slab s))) =
      ∫ t in P.cut s.castSucc..P.cut s.succ, q.eval t := by
  rw [TimePartition.slab,
    intervalIntegral.integral_of_le (P.cut_strictMono s.castSucc_lt_succ).le]

theorem TimePartition.rightRadau_actual_slab_low_exact_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) :
    ∃ (ri : Fin (j + 1) → ℝ) (r₀ ω₀ r ω : Fin (j + 2) → ℝ),
      StrictMono ri ∧
      (∀ u, 0 < ri u ∧ ri u < 1 ∧
        (heatRightRadauOrthogonalPolynomial_internal j).eval (ri u) = 0) ∧
      r₀ = Fin.snoc ri 1 ∧
      (∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ x : ℝ, q.eval x ∂(volume.restrict (Ioo 0 1))) =
          ∑ u : Fin (j + 2), ω₀ u * q.eval (r₀ u)) ∧
      r = (fun u => P.cut s.castSucc +
        (P.cut s.succ - P.cut s.castSucc) * r₀ u) ∧
      ω = (fun u => (P.cut s.succ - P.cut s.castSucc) * ω₀ u) ∧
      StrictMono r ∧
      (∀ u : Fin (j + 1),
        P.cut s.castSucc < r u.castSucc ∧ r u.castSucc < P.cut s.succ) ∧
      r (Fin.last (j + 1)) = P.cut s.succ ∧
      (∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ t in P.cut s.castSucc..P.cut s.succ, q.eval t) =
          ∑ u : Fin (j + 2), ω u * q.eval (r u)) ∧
      (∀ ω' : Fin (j + 2) → ℝ,
        (∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
          (∫ t in P.cut s.castSucc..P.cut s.succ, q.eval t) =
            ∑ u : Fin (j + 2), ω' u * q.eval (r u)) →
        ω' = ω) := by
  let a := P.cut s.castSucc
  let b := P.cut s.succ
  let d := b - a
  have hab : a < b := P.cut_strictMono s.castSucc_lt_succ
  have hdPos : 0 < d := sub_pos.mpr hab
  obtain ⟨ri, r₀, ω₀, hmono, hr₀, hroots, hunit⟩ :=
    heatRightRadau_actual_nodes_low_exact_internal j
  let r : Fin (j + 2) → ℝ := fun u => a + d * r₀ u
  let ω : Fin (j + 2) → ℝ := fun u => d * ω₀ u
  have hr₀Mono : StrictMono r₀ := by
    rw [hr₀]
    exact heatRightRadau_snoc_strictMono_internal ri 1 hmono
      (fun u => (hroots u).2.1)
  have hrMono : StrictMono r := by
    intro u v huv
    simpa only [r, add_comm] using
      add_lt_add_left (mul_lt_mul_of_pos_left (hr₀Mono huv) hdPos) a
  have hPhysicalExact : ∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
      (∫ t in a..b, q.eval t) =
        ∑ u : Fin (j + 2), ω u * q.eval (r u) := by
    intro q hq
    simpa only [r, ω, d] using
      heatRightRadau_affine_low_exact_internal a b hab r₀ ω₀ hunit q hq
  refine ⟨ri, r₀, ω₀, r, ω, hmono, hroots, hr₀, hunit,
    ?_, ?_, hrMono, ?_, ?_, ?_, ?_⟩
  · simp only [r, hr₀, a, b, d]
  · simp only [ω, a, b, d]
  · intro u
    have hlo : 0 < d * ri u := mul_pos hdPos (hroots u).1
    have hhi : d * ri u < d := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (hroots u).2.1 hdPos
    simp only [r, hr₀, Fin.snoc_castSucc]
    constructor <;> dsimp [a, b, d] at * <;> linarith
  · simp only [r, hr₀, Fin.snoc_last, a, b, d]
    ring
  · simpa only [a, b] using hPhysicalExact
  · intro ω' hω'
    have hω'' : ∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ t in a..b, q.eval t) =
          ∑ u : Fin (j + 2), ω' u * q.eval (r u) := by
      simpa only [a, b] using hω'
    exact heatRightRadau_generic_weights_unique_internal r hrMono.injective
      (fun q : ℝ[X] => ∫ t in a..b, q.eval t) ω' ω hω'' hPhysicalExact

end SpaceTimeOptimality.Optimality
