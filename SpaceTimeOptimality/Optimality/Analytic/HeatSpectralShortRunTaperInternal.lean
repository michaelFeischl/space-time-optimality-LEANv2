module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralAffineCorrectionInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimePartition

/-! A uniform endpoint correction across any finite run of short slabs.
Its support is counted by telescoping a truncated physical coordinate. -/

public section

open Polynomial MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private noncomputable def taper (h t : ℝ) : ℝ := max (1-t/h) 0

private theorem taper_slope {h s t : ℝ} (hh : 0<h) (hs : s<t) :
    |taper h t - taper h s|≤(t-s)/h := by
  have hmono : 1-t/h≤1-s/h := sub_le_sub_left (div_le_div_of_nonneg_right hs.le hh.le) 1
  have hle : taper h t≤taper h s := max_le_max hmono le_rfl
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  unfold taper
  rcases le_total (1-s/h) 0 with hl|hl
  · rw [max_eq_right hl,max_eq_right (hmono.trans hl),sub_self,neg_zero]
    exact div_nonneg (sub_nonneg.mpr hs.le) hh.le
  · rw [max_eq_left hl]
    have hl' := le_max_left (1-t/h) (0:ℝ)
    linarith only [hl',sub_div t s h]

private theorem taper_slab {a b eig h : ℝ} (hab : a<b) (ha : 0≤a) (heig : 0<eig) (hh : 0<h)
    (hshort : b-a≤eig⁻¹) :
    let P := heatSpectralAffineCorrectionInternal a (b-a) (taper h a) (taper h b)
    eig*(∫ t in a..b, (P.eval t)^2)+eig⁻¹*(∫ t in a..b, (P.derivative.eval t)^2) ≤
      (min b (h+eig⁻¹)-min a (h+eig⁻¹))*(eig+eig⁻¹/h^2) := by
  intro P
  have hs := sub_pos.mpr hab
  have hconst : 0≤eig+eig⁻¹/h^2 := by positivity
  by_cases hpre : a<h
  · have hc : min a (h+eig⁻¹)=a := min_eq_left (by have := inv_nonneg.mpr heig.le; linarith)
    have hc' : min b (h+eig⁻¹)=b := min_eq_left (by linarith)
    have hvals (t : ℝ) (ht : 0≤t) : 0≤taper h t ∧ taper h t≤1 := by
      exact ⟨le_max_right ..,max_le (by linarith only [div_nonneg ht hh.le]) zero_le_one⟩
    have hv₀ := hvals a ha
    have hv₁ := hvals b (ha.trans hab.le)
    have hpoint (t : ℝ) (ht : t∈Icc a b) : (P.eval t)^2≤1 := by
      let w := (t-a)/(b-a)
      have hw : 0≤w := div_nonneg (sub_nonneg.mpr ht.1) hs.le
      have hw' : 0≤1-w := sub_nonneg.mpr ((div_le_one₀ hs).mpr (sub_le_sub_right ht.2 a))
      have he : P.eval t=(1-w)*taper h a+w*taper h b := by
        simp only [P,heatSpectralAffineCorrectionInternal,eval_add,eval_C,eval_mul,eval_sub,eval_X,w]
        ring
      rw [he]
      apply (sq_le_one_iff₀ (add_nonneg (mul_nonneg hw' hv₀.1) (mul_nonneg hw hv₁.1))).mpr
      linarith only [mul_le_mul_of_nonneg_left hv₀.2 hw',mul_le_mul_of_nonneg_left hv₁.2 hw]
    have hmass := intervalIntegral.integral_mono_on (μ:=volume) hab.le ((P.continuous.pow 2).intervalIntegrable ..)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a b) hpoint
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hmass
    change (∫ t in a..b, (P.eval t)^2)≤b-a at hmass
    have hder (t : ℝ) : P.derivative.eval t=(taper h b-taper h a)/(b-a) := by simp [P,heatSpectralAffineCorrectionInternal]
    have hsl : |(taper h b-taper h a)/(b-a)|≤1/h := by
      rw [abs_div,abs_of_pos hs]
      apply (div_le_iff₀ hs).mpr
      exact (taper_slope hh hab).trans_eq (by ring)
    have hd2 := pow_le_pow_left₀ (abs_nonneg _) hsl 2
    rw [sq_abs] at hd2
    simp_rw [hder]
    rw [intervalIntegral.integral_const,smul_eq_mul,hc,hc']
    have hh' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2 hs.le) (inv_nonneg.mpr heig.le)
    exact (add_le_add (mul_le_mul_of_nonneg_left hmass heig.le) hh').trans_eq (by ring)
  · have hz (t : ℝ) (ht : h≤t) : taper h t=0 := max_eq_right (sub_nonpos.mpr ((one_le_div₀ hh).mpr ht))
    have hza := hz a (le_of_not_gt hpre)
    have hzb := hz b ((le_of_not_gt hpre).trans hab.le)
    have hp : P=0 := by simp [P,hza,hzb,heatSpectralAffineCorrectionInternal]
    rw [hp]
    simpa using mul_nonneg (sub_nonneg.mpr (min_le_min_right (h+eig⁻¹) hab.le)) hconst

/-- On a run of length S at least (Cg eig)⁻¹, with each slab of length
at most eig⁻¹, a continuous piecewise-affine nodal taper has value one
at zero, zero at S, and squared modal graph energy at most 2(1+Cg²).
The constant is independent of the number and ordering of short slabs. -/
theorem heatSpectralShortRun_leftTaper_internal {T : {t : ℝ // 0<t}} (I : TimePartition T)
    {eig Cg : ℝ} (heig : 0<eig) (hCg : 1≤Cg) (hT : (Cg*eig)⁻¹≤T.val)
    (hshort : ∀ i : Fin I.slabCount, I.cut i.succ-I.cut i.castSucc≤eig⁻¹) :
    ∃ (v : Fin (I.slabCount+1) → ℝ) (P : Fin I.slabCount → ℝ[X]),
      v 0=1 ∧ v (Fin.last I.slabCount)=0 ∧
      (∀ i, (P i).natDegree≤1 ∧ (P i).eval (I.cut i.castSucc)=v i.castSucc ∧ (P i).eval (I.cut i.succ)=v i.succ) ∧
      (∑ i, (eig*(∫ t in I.cut i.castSucc..I.cut i.succ, ((P i).eval t)^2)+
        eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ, ((P i).derivative.eval t)^2))) ≤ 2*(1+Cg^2) := by
  let h := min T.val eig⁻¹
  have hh : 0<h := lt_min T.property (inv_pos.mpr heig)
  have hc : 0<Cg := by linarith
  have hlow : (Cg*eig)⁻¹≤h := le_min hT (inv_anti₀ heig (le_mul_of_one_le_left heig.le hCg))
  let v := fun i : Fin (I.slabCount+1) => taper h (I.cut i)
  let P := fun i : Fin I.slabCount => heatSpectralAffineCorrectionInternal (I.cut i.castSucc)
    (I.cut i.succ-I.cut i.castSucc) (v i.castSucc) (v i.succ)
  refine ⟨v,P,?_,?_,?_,?_⟩
  · change max (1-I.cut 0/h) 0=1
    rw [show I.cut 0=0 from I.cut_zero]
    norm_num
  · change taper h (I.cut (Fin.last I.slabCount))=0
    rw [show I.cut (Fin.last _)=T.val from I.cut_last]
    exact max_eq_right (sub_nonpos.mpr ((one_le_div₀ hh).mpr (min_le_left ..)))
  · intro i
    have hs := sub_pos.mpr (I.cut_strictMono i.castSucc_lt_succ)
    have hs' := heatSpectralAffineCorrection_endpoints_internal hs (I.cut i.castSucc) (v i.castSucc) (v i.succ)
    refine ⟨?_,hs'.1,?_⟩
    · dsimp [P,heatSpectralAffineCorrectionInternal]
      compute_degree
    · simpa only [add_sub_cancel] using hs'.2
  · let z := fun i : Fin (I.slabCount+1) => min (I.cut i) (h+eig⁻¹)
    let coeff := eig+eig⁻¹/h^2
    have hcoeff : 0≤coeff := by dsimp [coeff]; positivity
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin I.slabCount) _ =>
      taper_slab (I.cut_strictMono i.castSucc_lt_succ)
        (show 0≤I.cut i.castSucc by rw [← I.cut_zero]; exact I.cut_strictMono.monotone (Fin.zero_le _)) heig hh (hshort i))
    apply hsum.trans
    change (∑ i : Fin I.slabCount, (z i.succ-z i.castSucc)*coeff)≤_
    rw [← Finset.sum_mul,Finset.sum_sub_distrib]
    have ht := (Fin.sum_univ_succ z).symm.trans (Fin.sum_univ_castSucc z)
    have hz : z 0=0 := by change min (I.cut 0) _=0; rw [show I.cut 0=0 from I.cut_zero,min_eq_left (by positivity : (0:ℝ)≤h+eig⁻¹)]
    have hm : (∑ i : Fin I.slabCount,z i.succ)-(∑ i : Fin I.slabCount,z i.castSucc)=z (Fin.last _) := by linarith only [ht,hz]
    rw [hm]
    have hsup : z (Fin.last _)≤2*eig⁻¹ :=
      (min_le_right ..).trans (by linarith only [show h≤eig⁻¹ from min_le_right ..])
    apply (mul_le_mul_of_nonneg_right hsup hcoeff).trans
    have einv : h⁻¹≤Cg*eig := (inv_le_comm₀ hh (mul_pos hc heig)).mpr hlow
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hh.le) einv 2
    dsimp [coeff]
    have hs : 2*eig⁻¹*(eig+eig⁻¹/h^2)=2+2*(eig⁻¹)^2*(h⁻¹)^2 := by field_simp <;> ring
    rw [hs]
    calc
      _ ≤ 2+2*(eig⁻¹)^2*(Cg*eig)^2 := by gcongr
      _ = _ := by field_simp <;> ring

end SpaceTimeOptimality.Optimality
