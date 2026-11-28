module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedSlabSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialTestMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointFormTransferInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal

/-! Every physical projected Radau slab equation satisfies the ordinary heat
form against its actual alternate tests, in arbitrary spatial dimension. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  {T : {t : ℝ // 0 < t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)

local notation "V" => SpatialH10 n Ω
local notation "H" => SpatialL2 n Ω

/-- Conditional local algebraic helper: its equation hypothesis is the full
physical collocation predicate, supplied by the actual solver in applications.
Every admissible polynomial test gives the alternate heat-form identity. -/
theorem heatPhysicalProjectedSlab_alternateMoment_internal
    (S D : Submodule ℝ V) (x : V)
    (f : Lp H 2 (volume.restrict (Ioo 0 T.val)))
    (U : PolynomialModule ℝ V)
    (hU : HeatPhysicalProjectedSlabEquationInternal n Ω I i j S D x f U)
    (ψ : PolynomialModule ℝ V) (hψ : ∀ m, j + 1 < m → ψ.coeff m = 0)
    (hs : ∀ t ∈ I.slab i, PolynomialModule.eval t ψ ∈ S)
    (hr : PolynomialModule.eval (I.cut i.succ) ψ ∈ D) :
    let J := spatialH10ValueContinuousInternal n Ω
    let F := (heatTemporalProjectLoadOnSlab n Ω T I (j + 2) f i).val
    let v := I.radauAdjointLocalInternal i j ψ
    (∫ t in I.cut i.castSucc..I.cut i.succ,
      inner ℝ (J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal U))) (J (v t))) +
      (∫ t in I.cut i.castSucc..I.cut i.succ, inner ℝ (PolynomialModule.eval t U) (v t)) =
      ∫ t in I.cut i.castSucc..I.cut i.succ, inner ℝ (PolynomialModule.eval t F) (J (v t)) := by
  intro J F v
  let A := spatialGelfandPivotCLMInternal n Ω
  let G : PolynomialModule ℝ (StrongDual ℝ V) := PolynomialModule.map ℝ A.toLinearMap F
  let DU := heatPolynomialModuleDerivativeInternal U
  let RU := (I.radauInterpolantPolynomialInternal i j U).val
  let RG := (I.radauInterpolantPolynomialInternal i j G).val
  let R := I.rightRadauSelectedPhysicalRuleAllInternal i j
  have hn : R.node = I.rightRadauNode i j := I.rightRadauSelectedPhysicalRuleAllInternal_node i j
  have hD := heatPolynomialModuleDerivative_coeff_eq_zero U (j + 1) hU.1
  have hG (m : ℕ) (hm : j + 2 < m) : G.coeff m = 0 := by
    change A (F.coeff m) = 0
    rw [(heatTemporalProjectLoadOnSlab n Ω T I (j + 2) f i).property m hm, map_zero]
  have hp (t : ℝ) (z : V) : (PolynomialModule.eval t G) z =
      inner ℝ (PolynomialModule.eval t F) (J z) := by
    rw [show PolynomialModule.eval t G = A (PolynomialModule.eval t F) from
      PolynomialModule.eval_map ℝ A.toLinearMap F t]
    exact spatialGelfandPivotCLMInternal_apply_apply n Ω _ z
  have hm := R.integral_inner_eval_map_internal J.toLinearMap DU ψ (j + 1) (j + 1)
    hD hψ (by omega)
  have hg := R.integral_inner_eval_map_internal (LinearMap.id : V →ₗ[ℝ] V) RU ψ
    (j + 1) (j + 1) (I.radauInterpolantPolynomialInternal i j U).property hψ (by omega)
  have hf := R.integral_dual_eval_internal (Z := V) RG ψ (j + 1) (j + 1)
    (I.radauInterpolantPolynomialInternal i j G).property hψ (by omega)
  have hu (l) : PolynomialModule.eval (R.node l) RU = PolynomialModule.eval (R.node l) U := by
    rw [hn]
    exact (I.radauInterpolantPolynomial_characterization_internal i j U).2 l
  have hrg (l) : PolynomialModule.eval (R.node l) RG = PolynomialModule.eval (R.node l) G := by
    rw [hn]
    exact (I.radauInterpolantPolynomial_characterization_internal i j G).2 l
  have stage (l) :
      inner ℝ (J (PolynomialModule.eval (R.node l) DU)) (J (PolynomialModule.eval (R.node l) ψ)) +
        inner ℝ (PolynomialModule.eval (R.node l) U) (PolynomialModule.eval (R.node l) ψ) =
        (PolynomialModule.eval (R.node l) G) (PolynomialModule.eval (R.node l) ψ) := by
    rw [hp, hn]
    apply hU.2.2.2.2
    by_cases hl : l = Fin.last (j + 1)
    · rw [ite_eq_left hl, hl, I.rightRadauNode_last]
      exact hr
    · rw [ite_eq_right hl]
      exact hs _ (I.rightRadauNode_mem_slab i j l)
  have moment :
      (∫ t in I.cut i.castSucc..I.cut i.succ,
        inner ℝ (J (PolynomialModule.eval t DU)) (J (PolynomialModule.eval t ψ))) +
        (∫ t in I.cut i.castSucc..I.cut i.succ,
          inner ℝ (PolynomialModule.eval t RU) (PolynomialModule.eval t ψ)) =
        ∫ t in I.cut i.castSucc..I.cut i.succ,
          (PolynomialModule.eval t RG) (PolynomialModule.eval t ψ) := by
    apply (congrArg₂ (· + ·) hm hg).trans
    apply Eq.trans _ hf.symm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    change R.weight l * inner ℝ (J (PolynomialModule.eval (R.node l) DU))
      (J (PolynomialModule.eval (R.node l) ψ)) +
      R.weight l * inner ℝ (PolynomialModule.eval (R.node l) RU)
        (PolynomialModule.eval (R.node l) ψ) = _
    rw [← mul_add, hu, hrg, stage]
  have transferred := (I.radauAdjointLocal_heatForm_iff_internal i j J DU U ψ G
    hD hU.1 hG hψ).mp moment
  simpa only [hp] using transferred

end SpaceTimeOptimality.Optimality
