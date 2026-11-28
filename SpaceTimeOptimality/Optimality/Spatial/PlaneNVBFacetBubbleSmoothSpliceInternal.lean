module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionCutoffInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleCoordinateInternal
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Calculus.AddTorsor.Coord

/-! Smooth positive approximations of a piecewise affine endpoint
coordinate, with a uniform Lipschitz bound and an interior support margin. -/

public section

open Set Filter Metric
open scoped Topology NNReal

namespace SpaceTimeOptimality.Optimality

private theorem cut_error (n : ℕ) (s : ℝ) :
    |((n:ℝ)+1)*(planeNVBCellBubbleCutoffInternal n s-max 0 s)|≤2 := by
  let N : ℝ := (n:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  change |N*(_-_)|≤2
  by_cases hs : s≤0
  · rw [max_eq_left hs,planeNVBCellBubbleCutoff_zero_internal n _ ((mul_nonpos_of_nonneg_of_nonpos hN.le hs).trans zero_le_one)]
    norm_num
  rw [max_eq_right (le_of_not_ge hs)]
  by_cases hh : 2≤N*s
  · rw [planeNVBCellBubbleCutoff_id_internal n _ hh]; simp
  have hb := planeNVBCellBubbleCutoff_bounds_internal n s (le_of_not_ge hs)
  apply abs_le.mpr
  constructor
  · rw [mul_sub]; linarith [mul_nonneg hN.le hb.1]
  · exact (mul_nonpos_of_nonneg_of_nonpos hN.le (sub_nonpos.mpr hb.2)).trans (by norm_num)

private theorem cut_eventually (s : NVBPlane → ℝ) (hs : Continuous s) {x : NVBPlane} (hx : 0<s x) :
    ∀ᶠ n : ℕ in atTop, (fun y => planeNVBCellBubbleCutoffInternal n (s y)) =ᶠ[𝓝 x] s := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/s x)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₁ := (div_lt_iff₀ hx).mp hN
  have hn' : (N:ℝ)≤n := by exact_mod_cast hn
  have hh : 2<((n:ℝ)+1)*s x := by nlinarith [mul_le_mul_of_nonneg_right hn' hx.le]
  filter_upwards [(continuous_const.mul hs).continuousAt.eventually (lt_mem_nhds hh)] with y hy
  exact planeNVBCellBubbleCutoff_id_internal n (s y) hy.le

private noncomputable def saturation (s : ℝ) := s*Real.smoothTransition (3-s)*Real.smoothTransition (s+2)

private theorem sat_smooth : ContDiff ℝ (⊤ : ℕ∞) saturation :=
  (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

private theorem sat_id {y : ℝ} (h : 0≤y) (h' : y≤2) : saturation y=y := by
  simp [saturation,Real.smoothTransition.one_of_one_le (show 1≤3-y by linarith),
    Real.smoothTransition.one_of_one_le (show 1≤y+2 by linarith)]

private theorem sat_range (y : ℝ) (hy : 0≤y) : 0≤saturation y ∧ saturation y≤3 := by
  by_cases h : 3≤y
  · simp [saturation,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
  have ha := Real.smoothTransition.nonneg (3-y)
  have hb := Real.smoothTransition.nonneg (y+2)
  exact ⟨mul_nonneg (mul_nonneg hy ha) hb,(mul_le_of_le_one_right (mul_nonneg hy ha)
    (Real.smoothTransition.le_one _)).trans ((mul_le_of_le_one_right hy (Real.smoothTransition.le_one _)).trans (le_of_not_ge h))⟩

private theorem sat_lip : ∃ C,LipschitzWith C saturation := by
  have hc : HasCompactSupport saturation := by
    apply (isCompact_Icc (a:=(-2:ℝ)) (b:=3)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    constructor
    · by_contra! h; exact hx (by simp [saturation,Real.smoothTransition.zero_of_nonpos (show x+2≤0 by linarith)])
    · by_contra! h; exact hx (by simp [saturation,Real.smoothTransition.zero_of_nonpos (show 3-x≤0 by linarith)])
  exact sat_smooth.lipschitzWith_of_hasCompactSupport hc (by simp)

/-- For U=g+c max(0,L), the smooth cutoffs qₙ remain globally bounded
and equi-Lipschitz. They vanish whenever (n+1)U≤1. At an interior
endpoint coordinate 0<U<2 off the splitting line they eventually agree
with U in a neighborhood. -/
theorem planeNVBFacetBubble_smoothSplice_internal (g L : NVBPlane→ℝ) (c : ℝ) {Kg KL : ℝ≥0}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hL : ContDiff ℝ (⊤ : ℕ∞) L) (lg : LipschitzWith Kg g) (lL : LipschitzWith KL L) :
    let U := fun x => g x+c*max 0 (L x)
    ∃ (q : ℕ → NVBPlane → ℝ) (K : ℝ≥0), (∀ n,ContDiff ℝ (⊤ : ℕ∞) (q n)) ∧
      (∀ n,LipschitzWith K (q n)) ∧ (∀ n x,0≤q n x ∧ q n x≤3) ∧
      (∀ (n : ℕ) x,((n:ℝ)+1)*U x≤1 → q n x=0) ∧
      ∀ x,L x≠0 → 0<U x → U x<2 → ∀ᶠ n : ℕ in atTop,q n=ᶠ[𝓝 x] U := by
  intro U
  let A := 2*|c|+1
  have hA : 0<A := by dsimp [A]; positivity
  let s (n : ℕ) x := g x+c*planeNVBCellBubbleCutoffInternal n (L x)
  let R (n : ℕ) x := A*planeNVBCellBubbleCutoffInternal n (A⁻¹*s n x)
  let q (n : ℕ) x := saturation (R n x)
  have hm n : ContDiff ℝ (⊤ : ℕ∞) (s n) :=
    hg.add (contDiff_const.mul ((planeNVBCellBubbleCutoff_smooth_internal n).comp hL))
  have hsm n : ContDiff ℝ (⊤ : ℕ∞) (R n) :=
    contDiff_const.mul ((planeNVBCellBubbleCutoff_smooth_internal n).comp (contDiff_const.mul (hm n)))
  obtain ⟨C,hC,hder⟩ := planeNVBCellBubbleCutoff_derivative_internal
  let B : ℝ≥0 := ⟨C,zero_le_one.trans hC⟩
  have hc n : LipschitzWith B (planeNVBCellBubbleCutoffInternal n) :=
    lipschitzWith_of_nnNorm_deriv_le ((planeNVBCellBubbleCutoff_smooth_internal n).differentiable (by simp)) (fun x => hder n x)
  have lc (w : ℝ) : LipschitzWith ‖w‖₊ (fun z : ℝ => w*z) := lipschitzWith_smul w
  obtain ⟨D,hD⟩ := sat_lip
  have ls n := lg.add ((lc c).comp ((hc n).comp lL))
  have hq n := hD.comp ((lc A).comp ((hc n).comp ((lc A⁻¹).comp (ls n))))
  refine ⟨q,_,(fun n => sat_smooth.comp (hsm n)),hq,?_,?_,?_⟩
  · intro n x
    have hpos : 0≤planeNVBCellBubbleCutoffInternal n (A⁻¹*s n x) := by
      by_cases h : 0≤A⁻¹*s n x
      · exact (planeNVBCellBubbleCutoff_bounds_internal n _ h).1
      · rw [planeNVBCellBubbleCutoff_zero_internal n _ ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)).trans zero_le_one)]
    exact sat_range _ (mul_nonneg hA.le hpos)
  · intro n x hx
    let N : ℝ := (n:ℝ)+1
    have herr := cut_error n (L x)
    have hmul := mul_le_mul_of_nonneg_left herr (abs_nonneg c)
    rw [←abs_mul] at hmul
    have he : N*s n x-N*U x=c*(N*(planeNVBCellBubbleCutoffInternal n (L x)-max 0 (L x))) := by
      dsimp [s,U]; ring
    have hle : N*s n x≤A := by
      have ha := (le_abs_self _).trans hmul
      rw [←he] at ha
      change N*U x≤1 at hx
      dsimp [A]; linarith
    have hl : N*(A⁻¹*s n x)≤1 := by
      calc
        _ = (N*s n x)/A := by ring
        _ ≤ 1 := (div_le_one hA).mpr hle
    dsimp [q,R]
    rw [planeNVBCellBubbleCutoff_zero_internal n _ hl,mul_zero,sat_id le_rfl (by norm_num)]
  · intro x hx hu hv
    have hU : Continuous U := hg.continuous.add (continuous_const.mul (continuous_const.max hL.continuous))
    have he : ∀ᶠ n : ℕ in atTop,s n=ᶠ[𝓝 x] U := by
      rcases lt_or_gt_of_ne hx with hn|hp
      · apply Eventually.of_forall
        intro n
        filter_upwards [hL.continuous.continuousAt.eventually (gt_mem_nhds hn)] with y hy
        change g y+c*_=g y+c*_
        rw [max_eq_left hy.le,planeNVBCellBubbleCutoff_zero_internal n _ ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.le).trans zero_le_one)]
      · filter_upwards [cut_eventually L hL.continuous hp] with n hn
        filter_upwards [hn,hL.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy hpos
        change g y+c*_=g y+c*_
        rw [hy,max_eq_right hpos.le]
    have ecut := cut_eventually (fun y => A⁻¹*U y) (continuous_const.mul hU) (x:=x) (mul_pos (inv_pos.mpr hA) hu)
    filter_upwards [he,ecut] with n hn en
    filter_upwards [hn,en,hU.continuousAt.eventually (lt_mem_nhds hu),hU.continuousAt.eventually (gt_mem_nhds hv)] with y hy ey hpos hlt
    change saturation (A*planeNVBCellBubbleCutoffInternal n (A⁻¹*s n y))=U y
    change planeNVBCellBubbleCutoffInternal n (A⁻¹*U y)=A⁻¹*U y at ey
    rw [hy,ey,←mul_assoc,mul_inv_cancel₀ hA.ne',one_mul,sat_id hpos.le hlt.le]

end SpaceTimeOptimality.Optimality
