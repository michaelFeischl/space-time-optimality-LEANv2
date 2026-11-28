module

public import SpaceTimeOptimality.Optimality.Analytic.HeatZeroMeanTestPrimitiveInternal
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A Banach-valued integrable function on an open bounded interval with zero
distributional derivative is almost everywhere one constant on that interval. -/
theorem heatZeroWeakDerivativeConstantInternal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (w : ℝ → E)
    (hw : Integrable w (volume.restrict (Ioo a b)))
    (hzero : ∀ φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, (deriv φ t) • w t ∂(volume.restrict (Ioo a b))) = 0) :
    ∃ c : E, w =ᵐ[volume.restrict (Ioo a b)] fun _ => c := by
  let U : Set ℝ := Ioo a b
  let μ : Measure ℝ := volume.restrict U
  let x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ U := by dsimp [x₀, U]; constructor <;> linarith
  obtain ⟨ρ, hρsupp, hρcompact, hρsmooth, hρrange, hρone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      ((isOpen_Ioo.mem_nhds_iff).mpr hx₀)
  let ρT : TestFunction (⟨U, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤ :=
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
  let A : ℝ := ∫ t : ℝ, ρT t
  have hApos : 0 < A :=
    ρT.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      ρT.hasCompactSupport hρnonneg hρnz
  have hAne : A ≠ 0 := ne_of_gt hApos
  have hwloc : LocallyIntegrable w μ := hw.locallyIntegrable
  have hρw : Integrable (fun t : ℝ => ρT t • w t) μ :=
    hwloc.integrable_smul_left_of_hasCompactSupport
      ρT.continuous ρT.hasCompactSupport
  let c : E := A⁻¹ • ∫ t : ℝ, ρT t • w t ∂μ
  have htest (ψ : TestFunction (⟨U, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
      (∫ t : ℝ, ψ t • (w t - c) ∂μ) = 0 := by
    let B : ℝ := ∫ t : ℝ, ψ t
    let C : ℝ := B / A
    let q : TestFunction (⟨U, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤ := ψ - C • ρT
    have hψint : Integrable (ψ : ℝ → ℝ) :=
      ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    have hqzero : (∫ t : ℝ, q t) = 0 := by
      change (∫ t : ℝ, ψ t - C * ρT t) = 0
      rw [integral_sub hψint (hρint.const_mul C), integral_const_mul]
      change B - C * A = 0
      dsimp only [C]
      rw [div_mul_cancel₀ B hAne, sub_self]
    obtain ⟨Q, -, hQderiv⟩ :=
      heatZeroMeanTestPrimitiveInternal a b hab q q.contDiff
        q.hasCompactSupport q.tsupport_subset hqzero
    have hqzeroW : (∫ t : ℝ, q t • w t ∂μ) = 0 := by
      simpa only [hQderiv] using hzero Q
    have hψw : Integrable (fun t : ℝ => ψ t • w t) μ :=
      hwloc.integrable_smul_left_of_hasCompactSupport
        ψ.continuous ψ.hasCompactSupport
    have hρcw : Integrable (fun t : ℝ => C • (ρT t • w t)) μ :=
      Integrable.smul C hρw
    have hlin : (∫ t : ℝ, ψ t • w t ∂μ) =
        C • (∫ t : ℝ, ρT t • w t ∂μ) := by
      have hqeq : (∫ t : ℝ, q t • w t ∂μ) =
          ∫ t : ℝ, (ψ t • w t) - C • (ρT t • w t) ∂μ := by
        congr 1
        funext t
        simp only [q, FunLike.coe_sub, FunLike.coe_smul,
          Pi.sub_apply, Pi.smul_apply, sub_smul, smul_smul, smul_eq_mul]
      rw [hqeq, integral_sub hψw hρcw, integral_smul] at hqzeroW
      exact sub_eq_zero.mp hqzeroW
    have hψU : (∫ t : ℝ, ψ t ∂μ) = B := by
      change (∫ t in U, ψ t) = ∫ t : ℝ, ψ t
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht => ψ.zero_on_compl (show t ∈ Uᶜ from ht))
    have hψc : Integrable (fun t : ℝ => ψ t • c) μ :=
      (hψint.mono_measure Measure.restrict_le_self).smul_const c
    have hψeq : (∫ t : ℝ, ψ t • w t ∂μ) =
        ∫ t : ℝ, ψ t • c ∂μ := by
      rw [integral_smul_const, hψU]
      calc
        (∫ t : ℝ, ψ t • w t ∂μ) = C • (∫ t : ℝ, ρT t • w t ∂μ) := hlin
        _ = B • c := by simp only [C, c, div_eq_mul_inv, smul_smul]
    have hψsub : (∫ t : ℝ, ψ t • (w t - c) ∂μ) =
        (∫ t : ℝ, ψ t • w t ∂μ) - (∫ t : ℝ, ψ t • c ∂μ) := by
      simp_rw [smul_sub]
      exact integral_sub hψw hψc
    rw [hψsub, hψeq, sub_self]
  have hlocal : LocallyIntegrableOn (fun t : ℝ => w t - c) U μ :=
    (hwloc.locallyIntegrableOn U).sub (locallyIntegrableOn_const c)
  have hae : ∀ᵐ t ∂μ, t ∈ U → w t - c = 0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
      (fun g hgd hgc hgs => by
        let ψ : TestFunction (⟨U, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤ :=
          ⟨g, hgd, hgc, hgs⟩
        simpa [ψ] using htest ψ)
  refine ⟨c, ?_⟩
  filter_upwards [hae, self_mem_ae_restrict measurableSet_Ioo] with t ht htU
  exact sub_eq_zero.mp (ht htU)

end SpaceTimeOptimality.Optimality
