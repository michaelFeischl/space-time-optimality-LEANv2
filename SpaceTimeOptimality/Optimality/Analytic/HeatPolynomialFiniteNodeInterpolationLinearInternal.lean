module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInterpolationInternal

/-! Linear interpolation of vector-valued polynomial data at distinct nodes. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

noncomputable def finiteNodeInterp {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r) (v : Fin k → Z) :
    PolynomialModule ℝ Z :=
  (Classical.choose (heatPolynomialModule_fin_nodes_existsUnique_internal r hr v)).val

theorem finiteNodeInterp_degree {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r) (v : Fin k → Z) :
    ∀ m, k ≤ m → (finiteNodeInterp r hr v).coeff m = 0 :=
  (Classical.choose (heatPolynomialModule_fin_nodes_existsUnique_internal r hr v)).property

theorem finiteNodeInterp_eval {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r) (v : Fin k → Z) (i : Fin k) :
    PolynomialModule.eval (r i) (finiteNodeInterp r hr v) = v i :=
  (Classical.choose_spec (heatPolynomialModule_fin_nodes_existsUnique_internal r hr v)).1 i

/-- The unique degree-`<k` polynomial interpolation operator is linear in its
stage values. The type has no regularity or solution-equation assumption. -/
noncomputable def heatPolynomialFiniteNodeInterpolationLinearInternal
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r) :
    (Fin k → Z) →ₗ[ℝ] PolynomialModule ℝ Z where
  toFun := finiteNodeInterp r hr
  map_add' v w := by
    apply heatPolynomialModule_eq_of_fin_nodes_internal r hr
    · exact finiteNodeInterp_degree r hr (v + w)
    · intro m hm
      simp only [PolynomialModule.coeff_add, Finsupp.add_apply]
      rw [finiteNodeInterp_degree r hr v m hm, finiteNodeInterp_degree r hr w m hm, add_zero]
    · intro i
      simp only [finiteNodeInterp_eval, map_add, Pi.add_apply]
  map_smul' c v := by
    apply heatPolynomialModule_eq_of_fin_nodes_internal r hr
    · exact finiteNodeInterp_degree r hr (c • v)
    · intro m hm
      change c • (finiteNodeInterp r hr v).coeff m = 0
      rw [finiteNodeInterp_degree r hr v m hm, smul_zero]
    · intro i
      simp only [finiteNodeInterp_eval, map_smul, Pi.smul_apply]
      rfl

/-- Characterization by coefficient degree and prescribed values at every node. -/
theorem heatPolynomialFiniteNodeInterpolationLinearInternal_spec
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r) (v : Fin k → Z) :
    (∀ m, k ≤ m → (heatPolynomialFiniteNodeInterpolationLinearInternal r hr v).coeff m = 0) ∧
      (∀ i, PolynomialModule.eval (r i)
        (heatPolynomialFiniteNodeInterpolationLinearInternal r hr v) = v i) := by
  constructor
  · exact finiteNodeInterp_degree r hr v
  · exact finiteNodeInterp_eval r hr v

/-- Extend stage data by a prescribed zero incoming value. -/
def heatPolynomialFiniteNodeZeroIncomingDataInternal
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {k : ℕ} :
    (Fin k → Z) →ₗ[ℝ] (Fin (k+1) → Z) where
  toFun v := Fin.cons 0 v
  map_add' v w := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp
  map_smul' c v := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp

/-- Interpolate a zero incoming value and `k` arbitrary stage values linearly. -/
noncomputable def heatPolynomialFiniteNodeZeroIncomingLinearInternal
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (a : ℝ) (r : Fin k → ℝ) (ha : a ∉ Set.range r)
    (hr : Function.Injective r) :
    (Fin k → Z) →ₗ[ℝ] PolynomialModule ℝ Z :=
  (heatPolynomialFiniteNodeInterpolationLinearInternal (Fin.cons a r)
    (Fin.cons_injective_of_injective ha hr)).comp
      heatPolynomialFiniteNodeZeroIncomingDataInternal

theorem heatPolynomialFiniteNodeZeroIncomingLinearInternal_spec
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (a : ℝ) (r : Fin k → ℝ) (ha : a ∉ Set.range r)
    (hr : Function.Injective r) (v : Fin k → Z) :
    (∀ m, k+1 ≤ m →
      (heatPolynomialFiniteNodeZeroIncomingLinearInternal a r ha hr v).coeff m = 0) ∧
    PolynomialModule.eval a (heatPolynomialFiniteNodeZeroIncomingLinearInternal a r ha hr v) = 0 ∧
    (∀ i, PolynomialModule.eval (r i)
      (heatPolynomialFiniteNodeZeroIncomingLinearInternal a r ha hr v) = v i) := by
  obtain ⟨hdeg, heval⟩ := heatPolynomialFiniteNodeInterpolationLinearInternal_spec
    (Fin.cons a r) (Fin.cons_injective_of_injective ha hr)
    (heatPolynomialFiniteNodeZeroIncomingDataInternal v)
  refine ⟨hdeg, ?_, ?_⟩
  · simpa [heatPolynomialFiniteNodeZeroIncomingLinearInternal,
      heatPolynomialFiniteNodeZeroIncomingDataInternal] using heval 0
  · intro i
    simpa [heatPolynomialFiniteNodeZeroIncomingLinearInternal,
      heatPolynomialFiniteNodeZeroIncomingDataInternal] using heval i.succ

end SpaceTimeOptimality.Optimality
