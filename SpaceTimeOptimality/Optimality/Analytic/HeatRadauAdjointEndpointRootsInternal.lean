module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauInteriorRootCountInternal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Root counts with multiplicity for annihilators of the alternative
Radau test space on an arbitrary physical child interval. -/

public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem weighted_square_no_positive (a b : ℝ) (hab : a<b) (W q s : ℝ[X])
    (hw : ∀ t∈Ioo a b, 0<W.eval t) (hq : q≠0) (hs : ∀ t∈Ioo a b, 0<s.eval t)
    (hz : (∫ t in a..b, W.eval t*(q.eval t)^2*s.eval t)=0) : False := by
  let f (t : ℝ) := W.eval t*(q.eval t)^2*s.eval t
  have hf : Continuous f := (W.continuous.mul (q.continuous.pow 2)).mul s.continuous
  have hint : IntegrableOn f (Ioo a b) volume :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hz' : (∫ t in Ioo a b, f t ∂volume)=0 := by
    rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo] at hz
    exact hz
  have hn : 0 ≤ᵐ[volume.restrict (Ioo a b)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a:=a) (b:=b))] with t ht
    exact mul_nonneg (mul_nonneg (hw t ht).le (sq_nonneg _)) (hs t ht).le
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hint).mp hz'
  have hqae : (fun t => q.eval t) =ᵐ[volume.restrict (Ioo a b)] fun _ => 0 := by
    filter_upwards [hzero,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a:=a) (b:=b))] with t ht hmem
    change W.eval t*(q.eval t)^2*s.eval t=0 at ht
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (hs t hmem).ne')).resolve_left (hw t hmem).ne')
  have hall := Measure.eqOn_open_of_ae_eq hqae isOpen_Ioo q.continuous.continuousOn continuousOn_const
  exact hq (q.eq_zero_of_infinite_isRoot ((Ioo_infinite hab).mono (fun _ ht => hall ht)))

private theorem quotient_root (a b : ℝ) (hab : a<b) (W q s : ℝ[X])
    (hw : ∀ t∈Ioo a b, 0<W.eval t) (hq : q≠0)
    (hz : (∫ t in a..b, W.eval t*(q.eval t)^2*s.eval t)=0) :
    ∃ t∈Ioo a b, s.eval t=0 := by
  by_contra hn
  push Not at hn
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hc : c∈Ioo a b := ⟨hac,hcb⟩
  rcases lt_or_gt_of_ne (hn c hc) with hcneg | hcpos
  · have hneg (t) (ht : t∈Ioo a b) : s.eval t<0 := by
      by_contra h
      obtain ⟨z,hz,hval⟩ := isPreconnected_Ioo.intermediate_value hc ht s.continuous.continuousOn
        (show 0∈Icc (s.eval c) (s.eval t) from ⟨hcneg.le,le_of_not_gt h⟩)
      exact hn z hz hval
    apply weighted_square_no_positive a b hab W q (-s) hw hq (fun t ht => by simpa using neg_pos.mpr (hneg t ht))
    simpa only [eval_neg,mul_neg,intervalIntegral.integral_neg,hz,neg_zero]
  · have hpos (t) (ht : t∈Ioo a b) : 0<s.eval t := by
      by_contra h
      obtain ⟨z,hz,hval⟩ := isPreconnected_Ioo.intermediate_value ht hc s.continuous.continuousOn
        (show 0∈Icc (s.eval t) (s.eval c) from ⟨le_of_not_gt h,hcpos.le⟩)
      exact hn z hz hval
    exact weighted_square_no_positive a b hab W q s hw hq hpos hz

/-- Orthogonality against all scalar polynomials of degree below d forces at
least d roots counted with multiplicity inside the open child. The weight can
be 1, or the positive final-endpoint factor b−t. -/
theorem heatRadauAdjointEndpoint_root_count_internal (a b : ℝ) (hab : a<b)
    (W p : ℝ[X]) (hw : ∀ t∈Ioo a b, 0<W.eval t) (hp : p≠0) (d : ℕ)
    (hort : ∀ q : ℝ[X], q.natDegree<d → (∫ t in a..b, W.eval t*p.eval t*q.eval t)=0) :
    d ≤ (p.roots.filter (fun t => t∈Ioo a b)).card := by
  classical
  let P (t : ℝ) := t∈Ioo a b
  let M := p.roots.filter P
  let q : ℝ[X] := (M.map fun t => X-C t).prod
  have hq : q≠0 := (monic_multisetProd_X_sub_C M).ne_zero
  by_contra h
  have hd : q.natDegree<d := (natDegree_multiset_prod_X_sub_C_eq_card M).trans_lt (lt_of_not_ge h)
  have hdiv : q∣p := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp M).mpr (Multiset.filter_le P p.roots)
  obtain ⟨s,hs⟩ := hdiv
  have hs0 : s≠0 := by intro h; apply hp; simpa [h] using hs
  have hz : (∫ t in a..b, W.eval t*(q.eval t)^2*s.eval t)=0 := by
    have he (t : ℝ) : W.eval t*(q.eval t)^2*s.eval t = W.eval t*p.eval t*q.eval t := by rw [hs,eval_mul]; ring
    simpa only [he] using hort q hd
  obtain ⟨r,hr,hroot⟩ := quotient_root a b hab W q s hw hq hz
  have hm : p.roots=M+s.roots := by rw [hs,roots_mul (mul_ne_zero hq hs0),roots_multiset_prod_X_sub_C]
  have hf : M.filter P=M := Multiset.filter_eq_self.mpr fun t ht => (Multiset.mem_filter.mp ht).2
  have he : M.card=M.card+(s.roots.filter P).card := by
    calc
      _ = (p.roots.filter P).card := rfl
      _ = _ := by rw [hm,Multiset.filter_add,hf,Multiset.card_add]
  have hpos : 0<(s.roots.filter P).card := Multiset.card_pos_iff_exists_mem.mpr
    ⟨r,Multiset.mem_filter.mpr ⟨(s.mem_roots hs0).mpr hroot,hr⟩⟩
  omega

end SpaceTimeOptimality.Optimality
