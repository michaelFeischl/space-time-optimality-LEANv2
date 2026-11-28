module

public import SpaceTimeOptimality.Optimality.Analytic.HeatLegendreEndpointKernelInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementProjectionIff
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroPolynomialImageEquality
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Exact energy of the endpoint complement of a polynomial in a real Hilbert
fiber, using the physical reproducing kernel on the actual time interval. -/

public section

open MeasureTheory Set Polynomial
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private theorem scalar_eval (p : PolynomialModule ℝ ℝ) (t : ℝ) :
    (PolynomialModule.equivPolynomial p).eval t = PolynomialModule.eval t p := by
  simp only [Polynomial.eval_eq_sum,PolynomialModule.eval]
  change p.coeff.sum (fun e a => a*t^e) = p.coeff.sum (fun e a => t^e • a)
  simp [smul_eq_mul,mul_comm]

private noncomputable def kernelPolynomial (a b : ℝ) (k : ℕ) (v : Z) : PolynomialModule ℝ Z :=
  (heatLegendreEndpointKernelInternal a b k) • PolynomialModule.single ℝ 0 v

private theorem kernel_degree (a b : ℝ) (hab : a<b) (k : ℕ) (v : Z) :
    ∀ n, k<n → (kernelPolynomial a b k v).coeff n=0 := by
  intro n hn
  simp [kernelPolynomial,coeff_eq_zero_of_natDegree_lt ((heatLegendreEndpointKernelInternal_degree a b hab k).trans_lt hn)]

private theorem kernel_eval (a b : ℝ) (k : ℕ) (v : Z) (t : ℝ) :
    PolynomialModule.eval t (kernelPolynomial a b k v) = (heatLegendreEndpointKernelInternal a b k).eval t • v := by
  simp [kernelPolynomial,PolynomialModule.eval_smul,PolynomialModule.eval_single]

private theorem kernel_pair (a b : ℝ) (hab : a<b) (k : ℕ) (v : Z) (P : PolynomialModule ℝ Z)
    (hp : ∀ n, k<n → P.coeff n=0) :
    ⟪heatPolynomialModule_evalLp_Ioc_internal a b hab (kernelPolynomial a b k v),
      heatPolynomialModule_evalLp_Ioc_internal a b hab P⟫_ℝ = ⟪v,PolynomialModule.eval b P⟫_ℝ := by
  let G := (innerSL ℝ v).toLinearMap
  let q := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ G P)
  have hcoe (n : ℕ) : q.coeff n=⟪v,P.coeff n⟫_ℝ := rfl
  have hdegree : q.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => by rw [hcoe,hp n hn,inner_zero_right])
  have he (t : ℝ) : q.eval t = ⟪v,PolynomialModule.eval t P⟫_ℝ :=
    (scalar_eval _ t).trans (PolynomialModule.eval_map ℝ G P t)
  rw [← he b,← heatLegendreEndpointKernelInternal_reproduces a b hab k q hdegree,L2.inner_def,intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal (kernelPolynomial a b k v) a b hab).coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp] with t ht hP
  change inner ℝ ((heatPolynomialModule_evalLp_Ioc_internal a b hab (kernelPolynomial a b k v)) t)
    ((heatPolynomialModule_evalLp_Ioc_internal a b hab P) t) = _
  change (heatPolynomialModule_evalLp_Ioc_internal a b hab (kernelPolynomial a b k v)) t = _ at ht
  change (heatPolynomialModule_evalLp_Ioc_internal a b hab P) t = _ at hP
  rw [ht,hP,he,kernel_eval,real_inner_smul_left]

variable [CompleteSpace Z]

/-- For every degree-k Hilbert-valued polynomial, the exact endpoint-complement
energy on (a,b] is its right endpoint norm squared times |I|/(k+1)². -/
theorem heatEndpointComplementProjection_polynomial_norm_sq_internal (a b : ℝ) (hab : a<b)
    (k : ℕ) (P : PolynomialModule ℝ Z) (hp : ∀ n, k<n → P.coeff n=0) :
    ‖heatEndpointComplementProjection Z a b hab k (heatPolynomialModule_evalLp_Ioc_internal a b hab P)‖^2 =
      (b-a)/((k:ℝ)+1)^2 * ‖PolynomialModule.eval b P‖^2 := by
  let L := heatPolynomialModule_evalLp_Ioc_internal (E := Z) a b hab
  let α := (b-a)/((k:ℝ)+1)^2
  let v := α • PolynomialModule.eval b P
  let K := kernelPolynomial a b k v
  have hK : ∀ n, k<n → K.coeff n=0 := kernel_degree a b hab k v
  have hright : PolynomialModule.eval b K = PolynomialModule.eval b P := by
    rw [kernel_eval,heatLegendreEndpointKernelInternal_eval_right a b hab k]
    change ((↑k+1)^2/(b-a)) • (α • _) = _
    rw [smul_smul,show ((k:ℝ)+1)^2/(b-a)*α=1 by dsimp [α]; field_simp [(sub_pos.mpr hab).ne']]
    exact one_smul _ _
  have he : L K = heatEndpointComplementProjection Z a b hab k (L P) := by
    apply (heatEndpointComplementProjection_eq_iff Z a b hab k _ _).mpr
    constructor
    · intro Q hQ hzero
      rw [kernel_pair a b hab k v Q hQ,hzero,inner_zero_right]
    · apply Submodule.le_orthogonal_orthogonal
      apply (heatEndpointZeroTemporalPolynomialSubmodule_mem_iff_image Z a b hab k _).mpr
      refine ⟨P-K,fun n hn => ?_,?_,?_⟩
      · change P.coeff n-K.coeff n=0
        rw [hp n hn,hK n hn,sub_self]
      · rw [map_sub,hright,sub_self]
      · apply Lp.ext
        filter_upwards [Lp.coeFn_sub (L P) (L K),(heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp,
          (heatPolynomialModule_eval_memLp_Ioc_internal K a b hab).coeFn_toLp,
          (heatPolynomialModule_eval_memLp_Ioc_internal (P-K) a b hab).coeFn_toLp] with t hs hP ht hsub
        rw [hs,Pi.sub_apply]
        change (L P t)-(L K t)=L (P-K) t
        change L P t = _ at hP
        change L K t = _ at ht
        change L (P-K) t = _ at hsub
        rw [hP,ht,hsub,map_sub]
  change ‖heatEndpointComplementProjection Z a b hab k (L P)‖^2=_
  rw [← he,← real_inner_self_eq_norm_sq (L K),kernel_pair a b hab k v K hK,hright]
  exact (real_inner_smul_left _ _ _).trans (congrArg (α*·) (real_inner_self_eq_norm_sq _))

/-- The sharp physical endpoint trace estimate follows from contraction of
the actual orthogonal projector. -/
theorem heatPolynomialModule_endpoint_norm_sq_le_internal (a b : ℝ) (hab : a<b) (k : ℕ)
    (P : PolynomialModule ℝ Z) (hp : ∀ n, k<n → P.coeff n=0) :
    (b-a)*‖PolynomialModule.eval b P‖^2 ≤ ((k:ℝ)+1)^2 * ‖heatPolynomialModule_evalLp_Ioc_internal a b hab P‖^2 := by
  let g := heatPolynomialModule_evalLp_Ioc_internal a b hab P
  have h := pow_le_pow_left₀ (norm_nonneg _) ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ.norm_starProjection_apply_le g) 2
  change ‖heatEndpointComplementProjection Z a b hab k g‖^2 ≤ ‖g‖^2 at h
  rw [heatEndpointComplementProjection_polynomial_norm_sq_internal a b hab k P hp] at h
  have hs : 0<((k:ℝ)+1)^2 := by positivity
  calc
    _ = (((b-a)/((k:ℝ)+1)^2)*‖PolynomialModule.eval b P‖^2)*((k:ℝ)+1)^2 := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right h hs.le).trans_eq (mul_comm _ _)

private theorem half_open_projection (a b : ℝ) (hab : a<b) (k : ℕ) (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    ∃! c : Fin (k+1) → Z, ∀ d : Fin (k+1) → Z,
      ⟪g - heatPolynomialModule_evalLp_Ioc_internal a b hab (heatTemporalPolynomial_ofCoeffs k c),
        heatPolynomialModule_evalLp_Ioc_internal a b hab (heatTemporalPolynomial_ofCoeffs k d)⟫_ℝ = 0 := by
  have transfer (μ : Measure ℝ) (hμ : μ=volume.restrict (Ioo a b))
      (hm : ∀ c : Fin (k+1) → Z, MemLp (fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k c)) 2 μ)
      (z : Lp Z 2 μ) :
      let ev := fun c : Fin (k+1) → Z => (hm c).toLp (fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k c))
      ∃! c : Fin (k+1) → Z, ∀ d : Fin (k+1) → Z, ⟪z-ev c,ev d⟫_ℝ=0 := by
    subst μ
    exact heatHilbertSlabPolynomialProjection_existsUnique_internal k a b hab z
  exact transfer _ restrict_Ioo_eq_restrict_Ioc.symm (fun c => heatPolynomialModule_eval_memLp_Ioc_internal _ a b hab) g

/-- For arbitrary physical L² data the full polynomial projection has its
unique continuous polynomial representative P. The endpoint-complement energy
is the sum of the full projection residual energy and the sharp endpoint term. -/
theorem heatEndpointComplementProjection_energy_existsUnique_internal (a b : ℝ) (hab : a<b) (k : ℕ)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    let L := heatPolynomialModule_evalLp_Ioc_internal (E := Z) a b hab
    ∃! P : PolynomialModule ℝ Z, (∀ n, k<n → P.coeff n=0) ∧
      (∀ Q : PolynomialModule ℝ Z, (∀ n,k<n → Q.coeff n=0) → ⟪g-L P,L Q⟫_ℝ=0) ∧
      ‖heatEndpointComplementProjection Z a b hab k g‖^2 = ‖g-L P‖^2 + (b-a)/((k:ℝ)+1)^2*‖PolynomialModule.eval b P‖^2 := by
  intro L
  let E := heatEndpointComplementProjection Z a b hab k
  have rep (Q : PolynomialModule ℝ Z) (hQ : ∀ n,k<n → Q.coeff n=0) :
      heatTemporalPolynomial_ofCoeffs k (fun i : Fin (k+1) => Q.coeff i.val) = Q := by
    apply PolynomialModule.ext
    ext n
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases hn : n < k+1
    · simp [hn]
    · simp [hn,hQ n (by omega)]
  have deg (c : Fin (k+1) → Z) (n : ℕ) (hn : k<n) : (heatTemporalPolynomial_ofCoeffs k c).coeff n=0 := by
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    simp [show ¬ n<k+1 by omega]
  obtain ⟨c,hc,hcu⟩ := half_open_projection a b hab k g
  let P := heatTemporalPolynomial_ofCoeffs k c
  let r := g-L P
  have horth (Q : PolynomialModule ℝ Z) (hQ : ∀ n,k<n → Q.coeff n=0) : ⟪r,L Q⟫_ℝ=0 := by
    rw [← rep Q hQ]
    exact hc _
  have hfix : E r = r := by
    symm
    apply (heatEndpointComplementProjection_eq_iff Z a b hab k _ _).mpr
    exact ⟨fun Q hQ _ => horth Q hQ,by simp⟩
  have hcross : ⟪r,E (L P)⟫_ℝ=0 := by
    have he := ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ).inner_starProjection_left_eq_right r (L P)
    change ⟪E r,L P⟫_ℝ = ⟪r,E (L P)⟫_ℝ at he
    rw [← he,hfix]
    exact horth P (deg c)
  refine ⟨P,⟨deg c,horth,?_⟩,?_⟩
  · have hsum : E g = r+E (L P) := by
      calc
        E g = E (r+L P) := congrArg E (sub_add_cancel _ _).symm
        _ = _ := by rw [map_add,hfix]
    change ‖E g‖^2 = ‖r‖^2 + _
    rw [hsum,norm_add_sq_real,hcross,mul_zero,add_zero,heatEndpointComplementProjection_polynomial_norm_sq_internal a b hab k P (deg c)]
  · rintro Q ⟨hQ,hfull,_⟩
    let d := fun i : Fin (k+1) => Q.coeff i.val
    have hd : heatTemporalPolynomial_ofCoeffs k d=Q := rep Q hQ
    have he : d=c := hcu d (fun e => by rw [hd]; exact hfull _ (deg e))
    exact hd.symm.trans (congrArg (heatTemporalPolynomial_ofCoeffs k) he)

end SpaceTimeOptimality.Optimality
