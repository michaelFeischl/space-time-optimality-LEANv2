module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSelectedUnitHighPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauActualSlabDegreeExactInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSnocOrderInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauRuleInternal

/-! The source-scoped selected unit rule transported to an actual positive time slab. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem TimePartition.rightRadau_selected_physical_rule_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (hRadauUnitHighExact :
      ∀ (m : ℕ) (ri : Fin (m + 1) → ℝ) (r ω : Fin (m + 2) → ℝ)
        (hri : StrictMono ri)
        (hroots : ∀ i, 0 < ri i ∧ ri i < 1 ∧
          (heatRightRadauOrthogonalPolynomial_internal m).eval (ri i) = 0)
        (hr : r = Fin.snoc ri 1)
        (hω : ∀ q : ℝ[X], q.degree < ((m + 2 : ℕ) : WithBot ℕ) →
          (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
            ∑ i : Fin (m + 2), ω i * q.eval (r i)),
        ∀ q : ℝ[X], q.natDegree ≤ 2 * (m + 2) - 2 →
          (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
            ∑ i : Fin (m + 2), ω i * q.eval (r i))
    (hRadauUnitWeightPos :
      ∀ (m : ℕ) (ri : Fin (m + 1) → ℝ) (r ω : Fin (m + 2) → ℝ)
        (hri : StrictMono ri)
        (hroots : ∀ i, 0 < ri i ∧ ri i < 1 ∧
          (heatRightRadauOrthogonalPolynomial_internal m).eval (ri i) = 0)
        (hr : r = Fin.snoc ri 1)
        (hω : ∀ q : ℝ[X], q.degree < ((m + 2 : ℕ) : WithBot ℕ) →
          (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
            ∑ i : Fin (m + 2), ω i * q.eval (r i)),
        ∀ i : Fin (m + 2), 0 < ω i)
    (hRadauUnitEndpointWeight :
      ∀ (m : ℕ) (ri : Fin (m + 1) → ℝ) (r ω : Fin (m + 2) → ℝ)
        (hri : StrictMono ri)
        (hroots : ∀ i, 0 < ri i ∧ ri i < 1 ∧
          (heatRightRadauOrthogonalPolynomial_internal m).eval (ri i) = 0)
        (hr : r = Fin.snoc ri 1)
        (hω : ∀ q : ℝ[X], q.degree < ((m + 2 : ℕ) : WithBot ℕ) →
          (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
            ∑ i : Fin (m + 2), ω i * q.eval (r i)),
        ω (Fin.last (m + 1)) = 1 / ((m + 2 : ℕ) : ℝ)^2) :
    ∃ R : HeatRightRadauRuleInternal (j + 2) (by omega)
        (P.cut s.castSucc) (P.cut s.succ)
        (P.cut_strictMono s.castSucc_lt_succ),
      R.node = (fun u : Fin (j + 2) =>
        P.cut s.castSucc +
          (P.cut s.succ - P.cut s.castSucc) *
            ((Fin.snoc (heatRightRadauUnitRule_internal j).1 1 :
              Fin (j + 2) → ℝ) u)) ∧
      R.weight = (fun u : Fin (j + 2) =>
        (P.cut s.succ - P.cut s.castSucc) *
          (heatRightRadauUnitRule_internal j).2 u) ∧
      (∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (P.slab s))) =
          ∑ u : Fin (j + 2), R.weight u * q.eval (R.node u)) := by
  let U := heatRightRadauUnitRule_internal j
  let r₀ : Fin (j + 2) → ℝ := Fin.snoc U.1 1
  let a := P.cut s.castSucc
  let b := P.cut s.succ
  let d := b - a
  let r : Fin (j + 2) → ℝ := fun u => a + d * r₀ u
  let ω : Fin (j + 2) → ℝ := fun u => d * U.2 u
  have hab : a < b := P.cut_strictMono s.castSucc_lt_succ
  have hdPos : 0 < d := sub_pos.mpr hab
  have hU := (heatRightRadau_unit_rule_iff j U).mp rfl
  rcases hU with ⟨hri, hroots, hlow⟩
  have hr₀Mono : StrictMono r₀ :=
    heatRightRadau_snoc_strictMono_internal U.1 1 hri
      (fun u => (hroots u).2.1)
  have hrMono : StrictMono r := by
    intro u v huv
    change a + d * r₀ u < a + d * r₀ v
    simpa only [add_comm] using
      add_lt_add_left (mul_lt_mul_of_pos_left (hr₀Mono huv) hdPos) a
  have hProps := heatRightRadau_selected_unit_high_properties_internal j
    hRadauUnitHighExact hRadauUnitWeightPos hRadauUnitEndpointWeight
  rcases hProps with ⟨hHigh, hPos, hEnd⟩
  have hSlab : ∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (P.slab s))) =
        ∑ u : Fin (j + 2), ω u * q.eval (r u) := by
    simpa only [r, ω, a, b, d, r₀, U] using
      (P.rightRadau_slab_degree_exact_internal s r₀ U.2 hHigh)
  have hFirst : a < r ⟨0, by omega⟩ := by
    change a < r (Fin.castSucc (⟨0, by omega⟩ : Fin (j + 1)))
    simp only [r, r₀, Fin.snoc_castSucc]
    exact lt_add_of_pos_right a (mul_pos hdPos (hroots ⟨0, by omega⟩).1)
  have hLast : r (Fin.last (j + 1)) = b := by
    simp only [r, r₀, Fin.snoc_last]
    dsimp [d]
    ring
  have hWeightPos : ∀ u : Fin (j + 2), 0 < ω u := by
    intro u
    exact mul_pos hdPos (hPos u)
  have hInterval : ∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
      (∫ t in a..b, q.eval t) =
        ∑ u : Fin (j + 2), ω u * q.eval (r u) := by
    intro q hq
    have h := hSlab q hq
    rw [P.rightRadau_slab_integral_eq_interval_internal s q] at h
    exact h
  have hLastWeight : ω (Fin.last (j + 1)) = d / ((j + 2 : ℕ) : ℝ)^2 := by
    dsimp only [ω]
    rw [hEnd]
    ring
  let R : HeatRightRadauRuleInternal (j + 2) (by omega) a b hab := {
    node := r
    weight := ω
    strictMono_node := hrMono
    first_gt_left := hFirst
    last_eq_right := hLast
    weight_pos := hWeightPos
    quadrature_exact := hInterval
    last_weight := hLastWeight
  }
  refine ⟨R, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact hSlab

end SpaceTimeOptimality.Optimality
