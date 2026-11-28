module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocInternal

/-! Endpoint comparison of physical time moments across the interface of
two leaves of the common time coarsening. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem heatTimeMoment_evalLp_sub_internal (a b : ℝ) (h : a<b) (P Q : PolynomialModule ℝ V) :
    heatPolynomialModule_evalLp_Ioc_internal a b h (P-Q)=
      heatPolynomialModule_evalLp_Ioc_internal a b h P-heatPolynomialModule_evalLp_Ioc_internal a b h Q := by
  apply Lp.ext
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal (P-Q) a b h).coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal P a b h).coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal Q a b h).coeFn_toLp,
    Lp.coeFn_sub (heatPolynomialModule_evalLp_Ioc_internal a b h P) (heatPolynomialModule_evalLp_Ioc_internal a b h Q)]
    with t hd hp hq hs
  exact hd.trans ((map_sub (PolynomialModule.eval t) P Q).trans ((congrArg₂ (·-·) hp hq).symm.trans hs.symm))

/-- The true degree-k time moment of u on a physical half-open slab. -/
@[expose] def IsHeatTimeMomentOnInternal (a b : ℝ) (h : a<b) (k : ℕ)
    (u : Lp V 2 (volume.restrict (Ioc a b))) (P : PolynomialModule ℝ V) : Prop :=
  (∀ m, k<m → P.coeff m=0) ∧ ∀ Q : PolynomialModule ℝ V, (∀ m, k<m → Q.coeff m=0) →
    ⟪u-heatPolynomialModule_evalLp_Ioc_internal a b h P,heatPolynomialModule_evalLp_Ioc_internal a b h Q⟫_ℝ=0

theorem heatTimeMomentOn_existsUnique_internal (a b : ℝ) (hab : a<b) (k : ℕ)
    (u : Lp V 2 (volume.restrict (Ioc a b))) :
    ∃! P, IsHeatTimeMomentOnInternal a b hab k u P := by
  obtain ⟨P,⟨hP,ho,_⟩,_⟩ := heatEndpointComplementProjection_energy_existsUnique_internal a b hab k u
  refine ⟨P,⟨hP,ho⟩,?_⟩
  intro Q hQ
  let L := heatPolynomialModule_evalLp_Ioc_internal (E:=V) a b hab
  have hD m (hm : k<m) : (Q-P).coeff m=0 := by
    change Q.coeff m-P.coeff m=0
    rw [hQ.1 m hm,hP m hm,sub_self]
  have h1 := hQ.2 (Q-P) hD
  have h2 := ho (Q-P) hD
  have hd : ⟪L (Q-P),L (Q-P)⟫_ℝ=0 := by
    have he : L (Q-P)=(u-L P)-(u-L Q) := by
      rw [show L (Q-P)=L Q-L P from heatTimeMoment_evalLp_sub_internal a b hab Q P]
      abel
    calc
      _ = ⟪(u-L P)-(u-L Q),L (Q-P)⟫_ℝ := congrArg (fun x => ⟪x,L (Q-P)⟫_ℝ) he
      _ = 0 := by rw [inner_sub_left,h2,h1,sub_self]
  have hz : L (Q-P)=0 := inner_self_eq_zero.mp hd
  have he : L Q=L P := sub_eq_zero.mp ((heatTimeMoment_evalLp_sub_internal a b hab Q P).symm.trans hz)
  exact heatPolynomialModule_evalLp_Ioc_injective_internal a b hab he

/-- Projection orthogonality controls the distance from the moment to any degree-k competitor. -/
theorem heatTimeMomentOn_polynomialDifference_le_internal {a b : ℝ} {h : a<b} {k : ℕ}
    {u : Lp V 2 (volume.restrict (Ioc a b))} {P : PolynomialModule ℝ V}
    (hP : IsHeatTimeMomentOnInternal a b h k u P) (Q : PolynomialModule ℝ V)
    (hQ : ∀ m, k<m → Q.coeff m=0) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b h (P-Q)‖^2 ≤
      ‖u-heatPolynomialModule_evalLp_Ioc_internal a b h Q‖^2 := by
  let L := heatPolynomialModule_evalLp_Ioc_internal (E:=V) a b h
  have hD m (hm : k<m) : (P-Q).coeff m=0 := by
    change P.coeff m-Q.coeff m=0
    rw [hP.1 m hm,hQ m hm,sub_self]
  have ho := hP.2 (P-Q) hD
  have he : u-L Q=(u-L P)+L (P-Q) := by
    rw [show L (P-Q)=L P-L Q from heatTimeMoment_evalLp_sub_internal a b h P Q]
    abel
  change ‖L (P-Q)‖^2 ≤ ‖u-L Q‖^2
  rw [he,norm_add_sq_real,ho,mul_zero,add_zero]
  linarith only [sq_nonneg ‖u-L P‖]

/-- At the right endpoint, the difference of the true local moment P
and any polynomial Q of the same degree is paid by the local L² error
of u against Q. Q may be the restriction of a longer slab's moment. -/
theorem heatTimeMomentOn_right_comparator_internal {a b : ℝ} {h : a<b} {k : ℕ}
    {u : Lp V 2 (volume.restrict (Ioc a b))} {P : PolynomialModule ℝ V}
    (hP : IsHeatTimeMomentOnInternal a b h k u P) (Q : PolynomialModule ℝ V)
    (hQ : ∀ m, k<m → Q.coeff m=0) :
    (b-a)*‖PolynomialModule.eval b P-PolynomialModule.eval b Q‖^2 ≤
      ((k:ℝ)+1)^2 * ‖u-heatPolynomialModule_evalLp_Ioc_internal a b h Q‖^2 := by
  have hD m (hm : k<m) : (P-Q).coeff m=0 := by
    change P.coeff m-Q.coeff m=0
    rw [hP.1 m hm,hQ m hm,sub_self]
  have hb := heatPolynomialModule_endpoint_norm_sq_le_internal a b h k (P-Q) hD
  rw [map_sub] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (heatTimeMomentOn_polynomialDifference_le_internal hP Q hQ) (sq_nonneg _))

/-- If the shorter predecessor lies in the coarse left slab and the
right slab obeys the original forward grading against that predecessor,
the coarse jump is controlled by its local polynomial error and the
jump at the same interface in the supplying partition. -/
theorem heatTimeMomentOn_coarseInterface_le_internal {a d t r Cg : ℝ} (had : a≤d) (hdt : d<t)
    (htr : t<r) (hCg : 1≤Cg) (hforward : r-t≤Cg*(t-d)) (k : ℕ)
    (u : Lp V 2 (volume.restrict (Ioc d t))) (short coarse : PolynomialModule ℝ V)
    (hs : IsHeatTimeMomentOnInternal d t hdt k u short) (hc : ∀ m,k<m → coarse.coeff m=0) (right : V) :
    min (t-a) (r-t)*‖PolynomialModule.eval t coarse-right‖^2 ≤
      2*Cg*(((k:ℝ)+1)^2*‖u-heatPolynomialModule_evalLp_Ioc_internal d t hdt coarse‖^2+
        min (t-d) (r-t)*‖PolynomialModule.eval t short-right‖^2) := by
  let m := min (t-a) (r-t)
  let e := PolynomialModule.eval t short
  let z := PolynomialModule.eval t coarse
  have hm : 0≤m := le_min (sub_nonneg.mpr (had.trans hdt.le)) (sub_nonneg.mpr htr.le)
  have hratio : m≤Cg*min (t-d) (r-t) := by
    rw [mul_min_of_nonneg _ _ (by linarith : 0≤Cg)]
    apply le_min ((min_le_right ..).trans hforward)
    exact (min_le_right ..).trans (le_mul_of_one_le_left (sub_nonneg.mpr htr.le) hCg)
  have hratio' : m≤Cg*(t-d) := (min_le_right ..).trans hforward
  have he := heatTimeMomentOn_right_comparator_internal hs coarse hc
  have htriangle : ‖z-right‖≤‖e-z‖+‖e-right‖ := by
    simpa only [← dist_eq_norm,dist_comm e z] using dist_triangle z e right
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
  have hbasic : ‖z-right‖^2≤2*(‖e-z‖^2+‖e-right‖^2) := by nlinarith only [hsq,sq_nonneg (‖e-z‖-‖e-right‖)]
  have hcg : 0≤Cg := by linarith
  change m*‖z-right‖^2≤_
  nlinarith only [mul_le_mul_of_nonneg_left hbasic hm,
    mul_le_mul_of_nonneg_right hratio' (sq_nonneg ‖e-z‖),
    mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖e-right‖),
    show Cg*((t-d)*‖e-z‖^2)≤_ from mul_le_mul_of_nonneg_left he hcg]

end SpaceTimeOptimality.Optimality
