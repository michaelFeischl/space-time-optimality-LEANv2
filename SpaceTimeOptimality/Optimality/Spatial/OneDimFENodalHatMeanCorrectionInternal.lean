module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFENodalHatDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatZeroMeanTestPrimitiveInternal
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A concrete smooth compact-support unit-integral test and an exact
zero-mean correction, for approximating the derivative of a nodal tent. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Every nonempty real open interval has a compactly supported smooth test
whose whole-line integral is exactly one. -/
theorem oneDimFENodalHat_exists_unitIntegralTest_internal
    (A B : ℝ) (hAB : A < B) :
    ∃ ρ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, ρ t) = 1 := by
  let x₀ : ℝ := (A+B)/2
  have hx₀ : x₀ ∈ Ioo A B := by dsimp [x₀]; constructor <;> linarith
  obtain ⟨ρ, hρsupp, hρcompact, hρsmooth, hρrange, hρone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      ((isOpen_Ioo.mem_nhds_iff).mpr hx₀)
  let ρT : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤ :=
    ⟨ρ, hρsmooth, hρcompact, hρsupp⟩
  have hρint : Integrable (ρT : ℝ → ℝ) :=
    ρT.continuous.integrable_of_hasCompactSupport ρT.hasCompactSupport
  have hρnonneg : 0 ≤ (ρT : ℝ → ℝ) := by
    intro t
    exact (hρrange ⟨t, rfl⟩).1
  have hρnz : ρT x₀ ≠ 0 := by
    change ρ x₀ ≠ 0
    rw [hρone]
    norm_num
  let C : ℝ := ∫ t : ℝ, ρT t
  have hC : 0 < C :=
    ρT.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      ρT.hasCompactSupport hρnonneg hρnz
  refine ⟨C⁻¹ • ρT, ?_⟩
  change (∫ t : ℝ, C⁻¹ * ρT t) = 1
  rw [integral_const_mul]
  change C⁻¹ * C = 1
  exact inv_mul_cancel₀ (ne_of_gt hC)

/-- Correct the integral of any smooth compactly supported test without
changing its support class. This is the exact mean-zero condition needed by
the already proved smooth primitive theorem. -/
theorem oneDimFENodalHat_zeroMeanCorrection_internal
    {A B : ℝ} (hAB : A < B)
    (q : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    ∃ ρ Q : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, ρ t) = 1 ∧
      Q = q - (∫ t : ℝ, q t) • ρ ∧
      (∫ t : ℝ, Q t) = 0 := by
  obtain ⟨ρ,hρ⟩ := oneDimFENodalHat_exists_unitIntegralTest_internal A B hAB
  refine ⟨ρ,q - (∫ t : ℝ, q t) • ρ,hρ,rfl,?_⟩
  have hq : Integrable (q : ℝ → ℝ) :=
    q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport
  have hρi : Integrable (ρ : ℝ → ℝ) :=
    ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [integral_sub hq (hρi.const_mul _), integral_const_mul, hρ]
  ring

end SpaceTimeOptimality.Optimality
