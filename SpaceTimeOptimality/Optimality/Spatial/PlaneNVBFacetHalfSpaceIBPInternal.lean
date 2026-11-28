module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleSmoothPatchInternal
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Directional integration by parts on an actual Euclidean half-plane
and all-point convergence of equi-Lipschitz smooth patch approximants. -/

public section

open Set Filter MeasureTheory Metric
open scoped Topology NNReal RealInnerProductSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBFacetFlux_pointwiseLimit_internal (φ : ℕ→NVBPlane→ℝ) (ψ : NVBPlane→ℝ) {K : ℝ≥0}
    (hK : ∀ n,LipschitzWith K (φ n)) (hc : Continuous ψ)
    (he : ∀ᵐ x ∂volume,∀ᶠ n : ℕ in atTop,φ n=ᶠ[𝓝 x] ψ) (x : NVBPlane) :
    Tendsto (fun n => φ n x) atTop (𝓝 (ψ x)) := by
  let S := {y : NVBPlane | Tendsto (fun n => φ n y) atTop (𝓝 (ψ y))}
  have hs : IsClosed S := (LipschitzWith.uniformEquicontinuous φ K hK).equicontinuous.isClosed_setOfPred_tendsto hc
  have hd : Dense S := Measure.dense_of_ae (μ:=volume) <| he.mono fun y h =>
    tendsto_const_nhds.congr' (h.mono fun n hn => hn.eq_of_nhds.symm)
  exact (hs.closure_eq ▸ hd x : x∈S)

private noncomputable def frameChart (b : OrthonormalBasis (Fin 2) ℝ NVBPlane) (a : NVBPlane) :
    (ℝ×ℝ) ≃ᵐ NVBPlane :=
  (((MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2→ℝ))).trans b.measurableEquiv.symm).trans (MeasurableEquiv.addLeft a))

private theorem chart_preserving (b : OrthonormalBasis (Fin 2) ℝ NVBPlane) (a : NVBPlane) :
    MeasurePreserving (frameChart b a) volume volume :=
  (measurePreserving_add_left volume a).comp (b.measurePreserving_repr_symm.comp
    ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm))

private theorem chart_apply (b : OrthonormalBasis (Fin 2) ℝ NVBPlane) (a : NVBPlane) (s t : ℝ) :
    frameChart b a (s,t)=a+s • b 0+t • b 1 := by
  change a+b.repr.symm (WithLp.toLp 2 ![s,t])=_
  rw [←b.sum_repr_symm,Fin.sum_univ_two]
  change a+(s • b 0+t • b 1)=_
  abel

private theorem line_isometry (a e : NVBPlane) (he : ‖e‖=1) : Isometry (fun s : ℝ => a+s • e) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,←sub_smul,norm_smul,he,mul_one]

private theorem deriv_all_zero {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ t,deriv f t)=0 := by
  have hi : Integrable (deriv f) volume := (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  rw [←integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic hi,compl_Iic]
  rw [hc.integral_Iic_deriv_eq hf 0,hc.integral_Ioi_deriv_eq hf 0,add_neg_cancel]

/-- The closed half-plane whose outward unit normal is the second
orthonormal frame vector. Its directional boundary measure in these
coordinates is ordinary arclength along the first frame vector. -/
theorem planeNVBFacetFlux_halfSpace_internal (b : OrthonormalBasis (Fin 2) ℝ NVBPlane)
    (a : NVBPlane) (f : NVBPlane→ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (e : NVBPlane) :
    let H := {x : NVBPlane | inner ℝ (x-a) (b 1)≤0}
    (∫ x in H,fderiv ℝ f x e)=inner ℝ (b 1) e*(∫ s : ℝ,f (a+s • b 0)) := by
  intro H
  let J := frameChart b a
  let Q := (univ : Set ℝ) ×ˢ Iic (0:ℝ)
  have Jp := chart_preserving b a
  have orth := orthonormal_iff_ite.mp b.orthonormal
  have hJ : J ⁻¹' H=Q := by
    ext ⟨s,t⟩
    change inner ℝ (frameChart b a (s,t)-a) (b 1)≤0 ↔ s∈univ ∧ t≤0
    rw [chart_apply,show a+s • b 0+t • b 1-a=s • b 0+t • b 1 by abel,inner_add_left,real_inner_smul_left,real_inner_smul_left,orth,orth]
    simp
  have hme : MeasurableEmbedding J := J.measurableEmbedding
  have hpm : MeasurePreserving J ((volume : Measure ℝ).prod (volume.restrict (Iic (0:ℝ)))) (volume.restrict H) := by
    have h := Jp.restrict_preimage_emb hme H
    rw [hJ] at h
    have hp : volume.restrict Q=(volume : Measure ℝ).prod (volume.restrict (Iic (0:ℝ))) := by
      change (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Iic (0:ℝ))=_
      rw [←Measure.prod_restrict,Measure.restrict_univ]
    exact hp ▸ h
  let F (i : Fin 2) (x : NVBPlane) := fderiv ℝ f x (b i)
  have hcon i : Continuous (F i) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs i : HasCompactSupport (F i) := (hc.fderiv ℝ).comp_left (g:=fun L : NVBPlane→L[ℝ]ℝ => L (b i)) (by simp)
  have hint i : Integrable (F i) (volume.restrict H) := (hcon i).integrable_of_hasCompactSupport (hcs i)
  have hdom i := hpm.integrable_comp_of_integrable (hint i)
  have line (u v : NVBPlane) (t : ℝ) : HasDerivAt (fun r : ℝ => f (u+r • v)) (fderiv ℝ f (u+t • v) v) t := by
    have hv := ((hasDerivAt_id t).smul_const v).const_add u
    simpa only [Function.comp_def,id_eq,one_smul] using (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hv
  have hn (u v : NVBPlane) : ContDiff ℝ 1 (fun t : ℝ => f (u+t • v)) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hnrm i : ‖b i‖=1 := b.orthonormal.norm_eq_one i
  have int₁ : (∫ x in H,F 1 x)=∫ s : ℝ,f (a+s • b 0) := by
    rw [←hpm.integral_comp hme,integral_prod (fun z => F 1 (J z)) (hdom 1)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro s
    let u := a+s • b 0
    have ht : ∀ t,F 1 (J (s,t))=deriv (fun r : ℝ => f (u+r • b 1)) t := fun t =>
      (chart_apply b a s t).symm ▸ (line u (b 1) t).deriv.symm
    have hcc := hc.comp_isClosedEmbedding (line_isometry u (b 1) (hnrm 1)).isClosedEmbedding
    simp_rw [ht]
    simpa [Function.comp_def] using hcc.integral_Iic_deriv_eq (hn u (b 1)) 0
  have int₀ : (∫ x in H,F 0 x)=0 := by
    rw [←hpm.integral_comp hme,integral_prod_symm (fun z => F 0 (J z)) (hdom 0)]
    suffices ht : ∀ t : ℝ,(∫ s : ℝ,F 0 (J (s,t)))=0 by simp_rw [ht,integral_zero]
    intro t
    let u := a+t • b 1
    have ht (s : ℝ) : F 0 (J (s,t))=deriv (fun r : ℝ => f (u+r • b 0)) s := by
      rw [(line u (b 0) s).deriv]
      change fderiv ℝ f (frameChart b a (s,t)) _=_
      rw [chart_apply,show a+s • b 0+t • b 1=u+s • b 0 by dsimp [u]; abel]
    have hcc := hc.comp_isClosedEmbedding (line_isometry u (b 0) (hnrm 0)).isClosedEmbedding
    simp_rw [ht]
    exact deriv_all_zero (hn u (b 0)) hcc
  have eqv := b.sum_repr' e
  rw [Fin.sum_univ_two] at eqv
  have hDe (x) : fderiv ℝ f x e=inner ℝ (b 0) e*F 0 x+inner ℝ (b 1) e*F 1 x := by
    nth_rw 1 [←eqv]
    simp [F,map_add,map_smul,smul_eq_mul]
  simp_rw [hDe]
  rw [integral_add ((hint 0).const_mul _) ((hint 1).const_mul _),integral_const_mul,integral_const_mul,int₀,int₁,mul_zero,zero_add]

end SpaceTimeOptimality.Optimality
