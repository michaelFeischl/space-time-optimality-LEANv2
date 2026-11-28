module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The auxiliary form in the proof of general quasi-orthogonality, in
Riesz coordinates on the finite spatial overlay. The solution and auxiliary
load use the squared-sum Hilbert norm. The pair of tests uses the maximum
of the two test norms. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

variable {U H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In Riesz coordinates the auxiliary form is b(z,v)+⟪g,w−v⟫. -/
noncomputable def heatAuxiliaryBilinearFormInternal (B : U →L[ℝ] (H →L[ℝ] ℝ)) :
    WithLp 2 (U × H) →L[ℝ] ((H × H) →L[ℝ] ℝ) :=
  let fst := ContinuousLinearMap.fst ℝ H H
  let snd := ContinuousLinearMap.snd ℝ H H
  let pull := (ContinuousLinearMap.compL ℝ (H × H) H ℝ).flip
  let I : H →L[ℝ] (H →L[ℝ] ℝ) := innerSL ℝ
  ((pull fst).comp (B.comp (WithLp.fstL 2 ℝ U H))) +
    ((pull (snd - fst)).comp (I.comp (WithLp.sndL 2 ℝ U H)))

theorem heatAuxiliaryBilinearForm_apply_internal (B : U →L[ℝ] (H →L[ℝ] ℝ))
    (x : WithLp 2 (U × H)) (y : H × H) :
    heatAuxiliaryBilinearFormInternal B x y = B x.fst y.1 + inner ℝ x.snd (y.2-y.1) := rfl

/-- The continuity bound is uniform over the choice of auxiliary subspace. -/
theorem heatAuxiliaryBilinearForm_norm_le_internal (B : U →L[ℝ] (H →L[ℝ] ℝ))
    (x : WithLp 2 (U × H)) :
    ‖heatAuxiliaryBilinearFormInternal B x‖ ≤ (‖B‖+2)*‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [heatAuxiliaryBilinearForm_apply_internal]
  have h₁ : ‖B x.fst y.1‖ ≤ ‖B‖*‖x‖*‖y‖ :=
    ((B x.fst).le_opNorm _).trans (mul_le_mul ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (p := 2) (α := U) (β := H) x) B.opNorm_nonneg)) (norm_fst_le _) (norm_nonneg _) (by positivity))
  have hdiff : ‖y.2-y.1‖ ≤ 2*‖y‖ := (norm_sub_le ..).trans (by linarith only [norm_fst_le y,norm_snd_le y])
  have h₂ := (norm_inner_le_norm (𝕜 := ℝ) x.snd (y.2-y.1)).trans
    (mul_le_mul (WithLp.norm_snd_le (p := 2) (α := U) (β := H) x) hdiff (norm_nonneg _) (norm_nonneg _))
  exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The scalar heat inf-sup estimate implies the paired auxiliary estimate.
Testing with (v,Π_G v) recovers b(z,v). Testing with (0,g) measures the
entire auxiliary load. The bound depends only on the base inf-sup constant. -/
theorem heatAuxiliaryBilinearForm_infSup_internal (B : U →L[ℝ] (H →L[ℝ] ℝ))
    (X : Submodule ℝ U) (D G : Submodule ℝ H) [G.HasOrthogonalProjection]
    (α : ℝ) (hα : 0<α)
    (hinf : ∀ z : X, α*‖z‖ ≤ ‖(B z.val).comp D.subtypeL‖)
    (x : WithLp 2 (U × H)) (hz : x.fst ∈ X) (hg : x.snd ∈ G) :
    (min α 1 / 2)*‖x‖ ≤ ‖(heatAuxiliaryBilinearFormInternal B x).comp (D.prod G).subtypeL‖ := by
  let R := (heatAuxiliaryBilinearFormInternal B x).comp (D.prod G).subtypeL
  have hbase : ‖(B x.fst).comp D.subtypeL‖ ≤ ‖R‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ R.opNorm_nonneg
    intro v
    let y : D.prod G := ⟨(v.val,G.starProjection v.val),v.property,G.starProjection_apply_mem _⟩
    have hn : ‖y‖ ≤ ‖v‖ := max_le le_rfl (G.norm_starProjection_apply_le _)
    have horth := Submodule.starProjection_inner_eq_zero (K := G) v.val x.snd hg
    have hy : R y = B x.fst v.val := by
      change B x.fst v.val + inner ℝ x.snd (G.starProjection v.val-v.val) = _
      rw [real_inner_comm, ← neg_sub v.val, inner_neg_left, horth, neg_zero, add_zero]
    exact (show ‖B x.fst v.val‖ ≤ ‖R‖*‖v‖ by
      rw [← hy]
      exact (R.le_opNorm y).trans (mul_le_mul_of_nonneg_left hn R.opNorm_nonneg))
  have hload : ‖x.snd‖ ≤ ‖R‖ := by
    let y : D.prod G := ⟨(0,x.snd),D.zero_mem,hg⟩
    have hn : ‖y‖ = ‖x.snd‖ := by change max ‖(0:H)‖ ‖x.snd‖ = _; rw [norm_zero,max_eq_right (norm_nonneg _)]
    have hy : R y = ‖x.snd‖^2 := by
      change B x.fst 0 + inner ℝ x.snd (x.snd-0) = _
      simp only [map_zero,sub_zero,zero_add,real_inner_self_eq_norm_sq]
    have h := R.le_opNorm y
    rw [hn,hy,Real.norm_of_nonneg (sq_nonneg _),pow_two] at h
    by_cases h0 : 0<‖x.snd‖
    · exact le_of_mul_le_mul_right h h0
    · exact (le_of_not_gt h0).trans R.opNorm_nonneg
  have htrial : ‖x‖ ≤ ‖x.fst‖+‖x.snd‖ := by
    have h := WithLp.prod_norm_sq_eq_of_L2 x
    nlinarith only [h,norm_nonneg x,norm_nonneg x.fst,norm_nonneg x.snd,
      mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd)]
  have hmin : 0≤min α 1 := le_min hα.le zero_le_one
  have h₁ := (mul_le_mul_of_nonneg_right (min_le_left α 1) (norm_nonneg x.fst)).trans ((hinf ⟨x.fst,hz⟩).trans hbase)
  have h₂ : min α 1*‖x.snd‖ ≤ ‖R‖ := (mul_le_mul_of_nonneg_right (min_le_right α 1) (norm_nonneg _)).trans (by simpa using hload)
  have hsum := mul_le_mul_of_nonneg_left htrial hmin
  rw [mul_add] at hsum
  change (min α 1/2)*‖x‖ ≤ ‖R‖
  linarith only [hsum,h₁,h₂]

end SpaceTimeOptimality.Optimality
