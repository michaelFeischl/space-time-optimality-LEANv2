module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralLongDiscrepancyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentInterfaceComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal

/-! Trace estimates for a genuine scalar coordinate of the discrepancy
between a continuous fine trial and its degree-k moment on a coarse slab. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Constant polynomial tests give zero mean in every fixed scalar mode. -/
theorem heatTimeMomentOn_scalarMean_internal {a b : ℝ} {h : a<b} {k : ℕ}
    {u : Lp E 2 (volume.restrict (Ioc a b))} {B : PolynomialModule ℝ E}
    (hm : IsHeatTimeMomentOnInternal a b h k u B) (v : ℝ → E)
    (hv : ⇑u =ᵐ[volume.restrict (Ioc a b)] v) (L : E →L[ℝ] ℝ) :
    (∫ t in a..b,L (v t-PolynomialModule.eval t B))=0 := by
  let e := (InnerProductSpace.toDual ℝ E).symm L
  let C := PolynomialModule.single ℝ 0 e
  have hc (n) (hn : k<n) : C.coeff n=0 := by
    change (Finsupp.single 0 e) n=0
    exact Finsupp.single_eq_of_ne (by omega)
  have H := hm.2 C hc
  rw [L2.inner_def] at H
  rw [intervalIntegral.integral_of_le h.le]
  refine (integral_congr_ae ?_).trans H
  filter_upwards [hv,(heatPolynomialModule_eval_memLp_Ioc_internal C a b h).coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal B a b h).coeFn_toLp,
    Lp.coeFn_sub u (heatPolynomialModule_evalLp_Ioc_internal a b h B)] with t ht hC hB hsub
  change L (v t-PolynomialModule.eval t B)=inner ℝ ((u-heatPolynomialModule_evalLp_Ioc_internal a b h B) t)
    (heatPolynomialModule_evalLp_Ioc_internal a b h C t)
  rw [hsub]
  change _=inner ℝ (u t-(heatPolynomialModule_evalLp_Ioc_internal a b h B) t)
    (heatPolynomialModule_evalLp_Ioc_internal a b h C t)
  rw [show heatPolynomialModule_evalLp_Ioc_internal a b h B t=PolynomialModule.eval t B from hB,
    show heatPolynomialModule_evalLp_Ioc_internal a b h C t=PolynomialModule.eval t C from hC,ht]
  simp only [C,PolynomialModule.eval_single,pow_zero,one_smul]
  exact (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply |>.symm

/-- The scalar derivative is the restriction of the actual glued fine
derivative of u minus the coarse polynomial. It controls both endpoint
traces and the endpoint affine correction in the respective regimes. -/
theorem TimePartition.spectralMomentDiscrepancy_internal {T : {t : ℝ // 0<t}} (F : TimePartition T)
    (U : Fin F.slabCount → PolynomialModule ℝ E) (v : ℝ→E) (hc : ContinuousOn v (Icc 0 T.val))
    (hv : ∀ i t,t∈Icc (F.cut i.castSucc) (F.cut i.succ) → v t=PolynomialModule.eval t (U i))
    {a s eig : ℝ} (ha : 0≤a) (hs : 0<s) (hb : a+s≤T.val) (he : 0<eig)
    {k : ℕ} (B : PolynomialModule ℝ E) (u : Lp E 2 (volume.restrict (Ioc a (a+s))))
    (hu : ⇑u =ᵐ[volume.restrict (Ioc a (a+s))] v)
    (hm : IsHeatTimeMomentOnInternal a (a+s) (lt_add_of_pos_right a hs) k u B) (L : E →L[ℝ] ℝ) :
    let d := fun t => L (v t-PolynomialModule.eval t B)
    ∃ g : Lp ℝ 2 (volume.restrict (Ioo a (a+s))),
      (∀ i,∀ᵐ t ∂(volume.restrict (F.slab i ∩ Ioo a (a+s))),
        g t=L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U i-B)))) ∧
      (eig*s≤1 →
        let P := heatSpectralAffineCorrectionInternal a s (d a) (d (a+s))
        eig*(∫ t in a..a+s,(P.eval t)^2)+eig⁻¹*(∫ t in a..a+s,(P.derivative.eval t)^2)≤6*eig⁻¹*‖g‖^2) ∧
      (1≤eig*s → ∀ y,y=a ∨ y=a+s →
        (d y)^2≤2*(eig*(∫ t in Ioo a (a+s),(d t)^2)+eig⁻¹*‖g‖^2)) := by
  intro d
  obtain ⟨G,hG,ftc⟩ := F.mapped_piecewisePolynomial_FTC_internal L (fun i => U i-B)
    (fun t => v t-PolynomialModule.eval t B) (fun i t ht => by rw [hv i t ht,map_sub])
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)
  let g := ((Lp.memLp G).mono_measure hμ).toLp G
  have hg : ⇑g =ᵐ[volume.restrict (Ioo a (a+s))] G := ((Lp.memLp G).mono_measure hμ).coeFn_toLp
  have inc (x y : ℝ) (hx : a≤x) (hxy : x≤y) (hy : y≤a+s) : d y-d x=∫ t in x..y,(g t:ℝ) := by
    have e := ftc x ⟨ha.trans hx,(hxy.trans hy).trans hb⟩ y ⟨(ha.trans hx).trans hxy,hy.trans hb⟩
    change d y-d x=∫ t in x..y,(G t:ℝ) at e
    rw [e,intervalIntegral.integral_of_le hxy,intervalIntegral.integral_of_le hxy,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hg.symm.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hx hy))))
  have hd : ContinuousOn d (Icc a (a+s)) := L.continuous.comp_continuousOn
    ((hc.mono (Icc_subset_Icc ha hb)).sub (heatTemporalPolynomial_eval_continuous_internal B).continuousOn)
  refine ⟨g,fun i => (hg.filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_right))).trans
    ((hG i).filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_left))),?_,?_⟩
  · exact fun h => heatSpectralShort_discrepancy_energy_internal hs he h d hd
      (heatTimeMomentOn_scalarMean_internal hm v hu L) g inc
  · intro h y hy
    exact heatSpectralLong_discrepancy_trace_internal (lt_add_of_pos_right a hs) he (by linarith) d hd g inc y hy

end SpaceTimeOptimality.Optimality
