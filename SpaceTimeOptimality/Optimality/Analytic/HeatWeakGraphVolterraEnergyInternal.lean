module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Positivity of the real Hilbert-valued zero-left time primitive on a
physical finite interval, by symmetry of the two time-order triangles. -/

public section

open MeasureTheory Set Filter
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- The full L² pairing of a real Hilbert-valued primitive with its
integrand equals half of its squared final value. -/
theorem heatVolterra_inner_energy_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a b : ℝ) (hab : a<b)
    (y : Lp E 2 (volume.restrict (Ioo a b))) :
    2*(∫ t, inner ℝ (y t) (∫ s in a..t, (y s : E)) ∂volume.restrict (Ioo a b)) =
      ‖∫ s in a..b, (y s : E)‖^2 := by
  let μ := volume.restrict (Ioo a b)
  let K (z : ℝ × ℝ) := inner ℝ (y z.1) (y z.2)
  let F := {z : ℝ × ℝ | z.2≤z.1}.indicator K
  have hy : Integrable (y : ℝ → E) μ := (Lp.memLp y).integrable (by norm_num)
  have hk : Integrable K (μ.prod μ) :=
    hy.op_fst_snd continuous_inner ⟨1, fun x z => by simpa only [one_mul] using norm_inner_le_norm (𝕜:=ℝ) x z⟩ hy
  have hf : Integrable F (μ.prod μ) := hk.indicator (measurableSet_le measurable_snd measurable_fst)
  have hne : ∀ᵐ z ∂μ.prod μ, z.1≠z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Eventually.of_forall (fun t => (μ.ae_ne t).mono (fun _ h => h.symm))
  have hfull : 2*(∫ z, F z ∂μ.prod μ)=∫ z, K z ∂μ.prod μ := by
    rw [two_mul,← integral_prod_swap F]
    conv_lhs => arg 2; rw [integral_prod_swap]
    refine (integral_add hf.swap hf).symm.trans (integral_congr_ae ?_)
    filter_upwards [hne] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · simp [F,K,le_of_lt h,not_le_of_gt h,real_inner_comm (y z.2) (y z.1)]
    · simp [F,K,le_of_lt h,not_le_of_gt h]
  have hhead (t : ℝ) (ht : t∈Ioo a b) :
      (∫ s, F (t,s) ∂μ)=inner ℝ (y t) (∫ s in a..t, (y s : E)) := by
    change (∫ s, (Iic t).indicator (fun s => inner ℝ (y t) (y s)) s ∂μ)=_
    rw [integral_indicator measurableSet_Iic,integral_inner hy.integrableOn]
    congr 1
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hs : Iic t∩Ioo a b=Ioc a t := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt ht.2⟩⟩
    rw [hs,intervalIntegral.integral_of_le ht.1.le]
  have htri : (∫ z, F z ∂μ.prod μ)=∫ t, inner ℝ (y t) (∫ s in a..t, (y s : E)) ∂μ :=
    (integral_prod F hf).trans (integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hhead))
  have hwhole : (∫ z, K z ∂μ.prod μ)=‖∫ s, (y s : E) ∂μ‖^2 :=
    (integral_prod_bilin (innerSL ℝ) hy hy).trans (real_inner_self_eq_norm_sq _)
  rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo]
  exact (congrArg (2*·) htri).symm.trans (hfull.trans hwhole)

end SpaceTimeOptimality.Optimality
