module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalFiniteElementInternal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Integration by parts on a physical interval cell with a Sobolev
test vanishing at its two endpoints, as in the ungraded reliability proof. -/

public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0<n})
variable {D : SpatialInterval} [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

/-- Every continuous representative on the closed spatial interval has
the same physical increments as the true Sobolev primitive. -/
theorem SpatialInterval.h10_increment_of_continuousRepresentative_internal
    (u : SpatialH10 n₁ D.openDomain) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc D.left D.right))
    (he : D.h10CoordinateValueInternal u =ᵐ[volume.restrict (Ioo D.left D.right)] w)
    {a b : ℝ} (ha : D.left≤a) (hab : a≤b) (hb : b≤D.right) :
    w b-w a=∫ t in a..b,(D.h10CoordinateDerivativeInternal u t:ℝ) := by
  obtain ⟨v,hv,_,_,hev,hinc⟩ := D.h10_exists_coordinatePrimitive_internal u
  have heq := hev.symm.trans he
  rw [restrict_Ioo_eq_restrict_Icc] at heq
  have same := Measure.eqOn_Icc_of_ae_eq volume D.left_lt_right.ne heq hv hw
  rw [← same ⟨ha.trans hab,hb⟩,← same ⟨ha,hab.trans hb⟩]
  exact hinc a b ha hab hb

/-- The endpoint flux terms vanish exactly when the Sobolev test
vanishes at both ends of the active or reduced spatial cell. -/
theorem SpatialInterval.h10_polynomial_cellIBP_internal
    (u : SpatialH10 n₁ D.openDomain) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc D.left D.right))
    (he : D.h10CoordinateValueInternal u =ᵐ[volume.restrict (Ioo D.left D.right)] w)
    (a b : ℝ) (ha : D.left≤a) (hab : a<b) (hb : b≤D.right) (wa : w a=0) (wb : w b=0)
    (q : ℝ[X]) :
    (∫ t in a..b,q.eval t * (D.h10CoordinateDerivativeInternal u t : ℝ))=
      -(∫ t in a..b,q.derivative.eval t*w t) := by
  let g := D.h10CoordinateDerivativeInternal u
  let W := fun t : ℝ => ∫ x in a..t,(g x:ℝ)
  have hg : IntervalIntegrable (g : ℝ→ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ:=volume) hab.le).mpr
      (show Integrable (g : ℝ → ℝ) (volume.restrict (Ioo a b)) from ((Lp.memLp g).mono_measure (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb))).integrable (by norm_num))
  have hsame (t : ℝ) (ht : t∈Icc a b) : W t=w t := by
    have e := SpatialInterval.h10_increment_of_continuousRepresentative_internal u w hw he ha ht.1 (ht.2.trans hb)
    simpa only [wa,sub_zero] using e.symm
  have hq : ContDiff ℝ 1 q.eval := q.contDiff_aeval (𝕜:=ℝ) 1
  have hac : AbsolutelyContinuousOnInterval W a b := hg.absolutelyContinuousOnInterval_intervalIntegral (c:=a) (by simp)
  have h := hq.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hac
  rw [hsame a ⟨le_rfl,hab.le⟩,hsame b ⟨hab.le,le_rfl⟩,wa,wb,mul_zero,mul_zero,sub_zero,zero_sub] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral] with t ht ht'
    exact congrArg (q.eval t * ·) (ht (uIoc_subset_uIcc ht') a (by simp)).deriv.symm
  · apply congrArg Neg.neg
    apply intervalIntegral.integral_congr
    intro t ht
    change deriv q.eval t * W t = q.derivative.eval t * w t
    rw [hsame t (by simpa only [uIcc_of_le hab.le] using ht)]
    exact congrArg (· * w t) (q.hasDerivAt t).deriv

end SpaceTimeOptimality.Optimality
