module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSelectedHighExactInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSelectedWeightPosInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauQuadratureWeightIdentitiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauActualSlabDegreeExactInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauActualSlabLowExactInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNode
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauRuleInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauFixedMeshSolvabilityInternal

/-! Constructive selected physical right-Radau rules and all-degree 1D solver. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The selected right-Radau nodes and weights give a complete positive
physical quadrature rule on each actual time slab. -/
noncomputable def TimePartition.rightRadauSelectedPhysicalRuleAllInternal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) :
    HeatRightRadauRuleInternal (j + 2) (by omega)
      (P.cut s.castSucc) (P.cut s.succ)
      (P.cut_strictMono s.castSucc_lt_succ) := by
  let U := heatRightRadauUnitRule_internal j
  let r₀ : Fin (j + 2) → ℝ := Fin.snoc U.1 1
  let a := P.cut s.castSucc
  let b := P.cut s.succ
  let d := b - a
  let r : Fin (j + 2) → ℝ := fun i => a + d * r₀ i
  let ω : Fin (j + 2) → ℝ := fun i => d * U.2 i
  have hab : a < b := P.cut_strictMono s.castSucc_lt_succ
  have hdPos : 0 < d := sub_pos.mpr hab
  obtain ⟨hri, hroots, _⟩ := (heatRightRadau_unit_rule_iff j U).mp rfl
  have hr₀Mono : StrictMono r₀ :=
    heatRightRadau_snoc_strictMono_internal U.1 1 hri
      (fun i => (hroots i).2.1)
  have hrMono : StrictMono r := by
    intro i l hil
    change a + d * r₀ i < a + d * r₀ l
    simpa only [add_comm] using
      add_lt_add_left (mul_lt_mul_of_pos_left (hr₀Mono hil) hdPos) a
  have hHigh : ∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
        ∑ i : Fin (j + 2), U.2 i * q.eval (r₀ i) := by
    intro q hq
    exact heatRightRadau_selected_unit_high_exact_internal j q hq
  have hPos : ∀ i : Fin (j + 2), 0 < U.2 i :=
    heatRightRadau_selected_weight_pos_internal j hHigh
  have hUnitInterval : ∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
      (∫ t in (0 : ℝ)..1, q.eval t) =
        ∑ i : Fin (j + 2), U.2 i * q.eval (r₀ i) := by
    intro q hq
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] using hHigh q hq
  have hEnd : U.2 (Fin.last (j + 1)) = 1 / ((j + 2 : ℕ) : ℝ)^2 := by
    apply heatRadau_unit_endpoint_weight_of_exact (by omega) r₀ U.2
      hr₀Mono.injective (Fin.last (j + 1))
    · simp only [r₀, Fin.snoc_last]
    · exact hPos
    · exact hUnitInterval
  have hSlab : ∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (P.slab s))) =
        ∑ i : Fin (j + 2), ω i * q.eval (r i) := by
    simpa only [r, ω, a, b, d, r₀, U] using
      (P.rightRadau_slab_degree_exact_internal s r₀ U.2 hHigh)
  have hInterval : ∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
      (∫ t in a..b, q.eval t) =
        ∑ i : Fin (j + 2), ω i * q.eval (r i) := by
    intro q hq
    have h := hSlab q hq
    rw [P.rightRadau_slab_integral_eq_interval_internal s q] at h
    exact h
  have hLastIndex : (⟨(j + 2) - 1, by omega⟩ : Fin (j + 2)) =
      Fin.last (j + 1) := by
    apply Fin.ext
    simp
  refine {
    node := r
    weight := ω
    strictMono_node := hrMono
    first_gt_left := ?_
    last_eq_right := ?_
    weight_pos := ?_
    quadrature_exact := hInterval
    last_weight := ?_
  }
  · change a < r (Fin.castSucc (⟨0, by omega⟩ : Fin (j + 1)))
    simp only [r, r₀, Fin.snoc_castSucc]
    exact lt_add_of_pos_right a (mul_pos hdPos (hroots ⟨0, by omega⟩).1)
  · rw [hLastIndex]
    simp only [r, r₀, Fin.snoc_last]
    dsimp [d]
    ring
  · intro i
    exact mul_pos hdPos (hPos i)
  · rw [hLastIndex]
    dsimp only [ω]
    rw [hEnd]
    ring

/-- The constructed rule uses exactly the selected physical nodes in the
collocation predicate. -/
theorem TimePartition.rightRadauSelectedPhysicalRuleAllInternal_node
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) :
    (P.rightRadauSelectedPhysicalRuleAllInternal s j).node = P.rightRadauNode s j := by
  rfl

/-- The literal one-dimensional fixed-mesh collocation problem has exactly
one solution for every degree `k≥2`, load, and initial `H` value. -/
theorem oneDimRadauCollocation_existsUnique_allDegrees_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :
    ∃! u, oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u :=
  oneDimRadauCollocation_existsUnique_of_physical_rules domain rootCount tEnd Q p k
    (fun i => Q.time.rightRadauSelectedPhysicalRuleAllInternal i (k.val - 2))
    (fun i => Q.time.rightRadauSelectedPhysicalRuleAllInternal_node i (k.val - 2))
    load u₀

end SpaceTimeOptimality.Optimality
