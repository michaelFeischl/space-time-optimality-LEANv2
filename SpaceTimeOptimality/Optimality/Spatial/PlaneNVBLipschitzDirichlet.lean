module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphPoincareNorm
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Basic.Real.Basic

/-! Strong closedness of energy-bounded spatial values and smooth interior
approximation of global Lipschitz Dirichlet representatives. -/

public section

open Set MeasureTheory Metric TopologicalSpace Filter
open scoped Topology Convolution

namespace SpaceTimeOptimality.Optimality

private theorem isClosed_hilbert_image_ball {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (C : ℝ) : IsClosed (T '' closedBall 0 C) := by
  let J (y : F) (z : F) := inner ℝ y z
  let S := (WeakDual.toStrongDual : WeakDual ℝ E → StrongDual ℝ E) ⁻¹' closedBall 0 C
  let G (v : WeakDual ℝ E) (z : F) := v (T.adjoint z)
  have hs : IsCompact S := WeakDual.isCompact_closedBall 0 C
  have cg : Continuous G := continuous_pi fun z => WeakDual.eval_continuous _
  have cj : Continuous J := continuous_pi fun z => continuous_id.inner continuous_const
  suffices T '' closedBall 0 C = J ⁻¹' (G '' S) by rw [this]; exact (hs.image cg).isClosed.preimage cj
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E u),?_,?_⟩
    · simpa [S,mem_closedBall,dist_zero_right] using hu
    · exact funext fun z => T.adjoint_inner_right u z
  · rintro ⟨v,hv,eq⟩
    let u := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual v)
    refine ⟨u,?_,?_⟩
    · simpa [S,u,mem_closedBall,dist_zero_right] using hv
    · apply ext_inner_right ℝ
      intro z
      rw [←T.adjoint_inner_right]
      have e : inner ℝ u (T.adjoint z) = v (T.adjoint z) := by
        rw [←InnerProductSpace.toDual_apply_apply]
        simp [u]
      exact e.trans (congrFun eq z)

/-- The physical L² values of a closed Dirichlet energy ball are strongly closed. -/
theorem spatialH10_isClosed_bounded_values (n : {d : ℕ // 0<d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (C : ℝ) :
    IsClosed ((spatialH10ValueContinuousInternal n Ω) '' closedBall 0 C) :=
  isClosed_hilbert_image_ball _ C

private theorem smooth_lipschitz_approx {K : NNReal} {f : NVBPlane → ℝ} (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0<ε) :
    ∃ g : NVBPlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ LipschitzWith K g ∧
      ∀ x, dist (g x) (f x) ≤ K.val * ε := by
  let φ : ContDiffBump (0 : NVBPlane) := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  let w := φ.normed volume
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)
  let g := convolution w f L volume
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.continuous.locallyIntegrable,?_,?_⟩
  · have hi (x : NVBPlane) : Integrable (fun y => w y*f (x-y)) :=
      φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right L
        φ.continuous_normed.locallyIntegrable hf.continuous x
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(∫ t,w t*f (x-t))-(∫ t,w t*f (y-t))‖ ≤ _
    rw [←integral_sub (hi x) (hi y)]
    apply (norm_integral_le_integral_norm _).trans
    have bound (t : NVBPlane) : ‖w t*f (x-t)-w t*f (y-t)‖ ≤ w t*(K.val*dist x y) := by
      rw [←mul_sub,norm_mul,Real.norm_of_nonneg (φ.nonneg_normed t)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      have e := hf.dist_le_mul (x-t) (y-t)
      rw [dist_eq_norm,dist_sub_right] at e
      exact e
    have mono := integral_mono ((hi x).sub (hi y)).norm
      (φ.integrable_normed.mul_const (K.val*dist x y)) bound
    apply mono.trans_eq
    rw [integral_mul_const,φ.integral_normed,one_mul]
    rfl
  · intro x
    apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro y hy
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hy.le K.property)

private theorem smooth_clip :
    ∃ (H : ℝ → ℝ) (A : NNReal), ContDiff ℝ (⊤ : ℕ∞) H ∧ LipschitzWith A H ∧
      (∀ s, |s| ≤ 1 → H s=0) ∧ ∀ s, |H s-s| ≤ 2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let B (s : ℝ) := s*b s
  have bc : ContDiff ℝ (⊤ : ℕ∞) B := contDiff_id.mul b.contDiff
  have compact : HasCompactSupport B := b.hasCompactSupport.mul_left
  obtain ⟨A,hl⟩ := bc.lipschitzWith_of_hasCompactSupport compact (by simp)
  refine ⟨fun s => s-B s,1+A,contDiff_id.sub bc,LipschitzWith.id.sub hl,?_,?_⟩
  · intro s hs
    have hb : b s=1 := b.one_of_mem_closedBall (by simpa [b,Real.dist_eq] using hs)
    simp [B,hb]
  · intro s
    rw [sub_sub_cancel_left,abs_neg,show B s=s*b s from rfl,abs_mul,abs_of_nonneg b.nonneg]
    by_cases h : |s| ≤ 2
    · exact (mul_le_of_le_one_right (abs_nonneg _) b.le_one).trans h
    · have zero : b s=0 := b.zero_of_le_dist (by simpa [b,Real.dist_eq] using (le_of_not_ge h))
      simp [zero]

private theorem approximate_dirichlet_tests (Ω : Opens NVBPlane) [hb : Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {f : NVBPlane → ℝ} {K : NNReal} (hf : LipschitzWith K f) (hz : Set.EqOn f 0 (Ω : Set NVBPlane)ᶜ) :
    ∃ (B : NNReal) (D : ℝ), 0≤D ∧ ∀ ε : ℝ, 0<ε → ∃ φ : TestFunction Ω ℝ ⊤,
      LipschitzWith B φ ∧ ∀ x, |φ x - f x| ≤ D*ε := by
  obtain ⟨H,A,hs,hl,hzH,he⟩ := smooth_clip
  refine ⟨A*K,2*(K.val+1)+K.val,by linarith [K.property],?_⟩
  intro ε hε
  obtain ⟨g,cg,lg,near⟩ := smooth_lipschitz_approx hf hε
  let δ := (K.val+1)*ε
  have posδ : 0<δ := mul_pos (by linarith [K.property]) hε
  let F (x : NVBPlane) := δ*H (g x/δ)
  have smooth : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_const.mul (hs.comp (cg.div_const _))
  have lip : LipschitzWith (A*K) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |δ*H (g x/δ)-δ*H (g y/δ)|≤ _
    rw [←mul_sub,abs_mul,abs_of_pos posδ]
    have bound := hl.dist_le_mul (g x/δ) (g y/δ)
    rw [Real.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos posδ] at bound
    apply (mul_le_mul_of_nonneg_left bound posδ.le).trans
    change δ*(A.val*(|g x-g y|/δ)) ≤ A.val*K.val*dist x y
    rw [show δ*(A.val*(|g x-g y|/δ))=A.val*|g x-g y| by field_simp]
    exact (mul_le_mul_of_nonneg_left (lg.dist_le_mul x y) A.property).trans_eq (mul_assoc ..).symm
  have support : tsupport F ⊆ {x | δ≤|g x|} := by
    apply closure_minimal _ (isClosed_le continuous_const cg.continuous.abs)
    intro x hx
    change δ≤|g x|
    by_contra! h
    apply hx
    have eq := hzH (g x/δ) (by rw [abs_div,abs_of_pos posδ]; exact (div_le_one posδ).mpr h.le)
    simp [F,eq]
  have inside : tsupport F ⊆ (Ω : Set NVBPlane) := by
    intro x hx
    by_contra h
    have hbound := near x
    rw [hz h,Pi.zero_apply,Real.dist_eq,sub_zero] at hbound
    have hlow := support hx
    change (K.val+1)*ε≤|g x| at hlow
    linarith
  let φ : TestFunction Ω ℝ ⊤ := ⟨F,smooth,(Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_tsupport _,hb.out.subset inside⟩),inside⟩
  refine ⟨φ,lip,?_⟩
  intro x
  have happrox : |F x-g x|≤2*δ := by
    rw [show F x-g x=δ*(H (g x/δ)-g x/δ) by dsimp [F]; field_simp,
      abs_mul,abs_of_pos posδ,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (he _) posδ.le
  have h := dist_triangle (F x) (g x) (f x)
  change dist (F x) (f x) ≤ _
  have sum := (add_le_add happrox (near x))
  exact h.trans (sum.trans_eq (by dsimp [δ]; ring))

/-- A globally Lipschitz real function that vanishes off a bounded open
planar domain represents a member of the Dirichlet energy space. -/
theorem exists_spatialH10_of_lipschitz_zero_exterior
    (Ω : Opens NVBPlane) [hb : Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {K : NNReal} {f : NVBPlane → ℝ} (hf : LipschitzWith K f) (hz : EqOn f 0 (Ω : Set NVBPlane)ᶜ) :
    ∃ u : SpatialH10 ⟨2,by decide⟩ Ω,
      (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x)
        =ᵐ[volume.restrict (Ω : Set NVBPlane)] f := by
  let n₂ : {d : ℕ // 0<d} := ⟨2,by decide⟩
  let μ := volume.restrict (Ω : Set NVBPlane)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.out.measure_lt_top.ne
  have support : tsupport f ⊆ closure (Ω : Set NVBPlane) := by
    apply closure_mono
    intro x hx
    by_contra h
    exact hx (hz h)
  have compact : HasCompactSupport f :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.out.closure⟩).of_isClosed_subset
      (isClosed_tsupport _) support
  have mem : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport compact
  let F : SpatialL2 n₂ Ω := mem.toLp f
  let T := spatialH10ValueContinuousInternal n₂ Ω
  obtain ⟨B,D,hD,φ⟩ := approximate_dirichlet_tests Ω hf hz
  let A : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2:ENNReal).toReal⁻¹)
  have hA : 0 ≤ A := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  let C := A*B.val
  have nearF (ε : ℝ) (hε : 0<ε) : ∃ v : SpatialH10 n₂ Ω, ‖v‖≤C ∧ ‖T v-F‖ ≤ A*(D*ε) := by
    obtain ⟨ψ,hψ,err⟩ := φ ε hε
    let V := spatialSmoothGraph n₂ Ω ψ
    have hV : V ∈ spatialSmoothGraphClosure n₂ Ω := subset_closure ⟨ψ,rfl⟩
    let v : SpatialH10 n₂ Ω := ⟨⟨V.1,V.2,hV⟩⟩
    have gv : v.gradient n₂ Ω=V.2 := ((SpatialH10.mem_graph_iff_eq_gradient n₂ Ω v V.2).mp hV).symm
    have cg : Continuous (gradient (ψ : NVBPlane → ℝ)) :=
      (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (ψ.contDiff.continuous_fderiv (by simp))
    have sg : HasCompactSupport (gradient (ψ : NVBPlane → ℝ)) := (ψ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
    have aeG : ⇑(show Lp NVBPlane 2 μ from V.2) =ᵐ[μ] gradient (ψ : NVBPlane → ℝ) :=
      (cg.memLp_of_hasCompactSupport (μ:=μ) (p:=2) sg).coeFn_toLp
    have aeV : ⇑(show Lp ℝ 2 μ from V.1) =ᵐ[μ] ψ :=
      (ψ.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) ψ.hasCompactSupport).coeFn_toLp
    refine ⟨v,?_,?_⟩
    · rw [spatialH10_norm_eq_gradientNorm,SpatialH10.gradientNorm,gv]
      apply Lp.norm_le_of_ae_bound B.property
      filter_upwards [aeG] with x hx
      rw [hx,gradient,LinearIsometryEquiv.norm_map]
      exact norm_fderiv_le_of_lipschitz ℝ hψ
    · change ‖(show Lp ℝ 2 μ from V.1)-(show Lp ℝ 2 μ from F)‖≤ A*(D*ε)
      apply Lp.norm_le_of_ae_bound (mul_nonneg hD hε.le)
      filter_upwards [Lp.coeFn_sub (show Lp ℝ 2 μ from V.1) (show Lp ℝ 2 μ from F),aeV,mem.coeFn_toLp] with x eq h₁ h₂
      change (show Lp ℝ 2 μ from F) x = f x at h₂
      have same : ((show Lp ℝ 2 μ from V.1)-(show Lp ℝ 2 μ from F)) x = ψ x-f x :=
        eq.trans (congrArg₂ (·-·) h₁ h₂)
      exact (congrArg norm same).le.trans (err x)
  have belongs : (show SpatialL2 n₂ Ω from F) ∈ T '' closedBall 0 C := by
    rw [← (spatialH10_isClosed_bounded_values n₂ Ω C).closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let η := ε/(A*D+1)
    have pos : 0 < A*D+1 := by linarith [mul_nonneg hA hD]
    have posη : 0<η := div_pos hε pos
    obtain ⟨v,hv,near⟩ := nearF η posη
    refine ⟨T v,⟨v,by simpa [mem_closedBall] using hv,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    apply near.trans_lt
    have h := div_mul_cancel₀ ε pos.ne'
    change A*(D*η)<ε
    have h' : η*(A*D+1)=ε := h
    nlinarith only [h',posη]
  obtain ⟨u,_,hu⟩ := belongs
  refine ⟨u,?_⟩
  change u.value.val=F at hu
  rw [hu]
  exact mem.coeFn_toLp

end SpaceTimeOptimality.Optimality
