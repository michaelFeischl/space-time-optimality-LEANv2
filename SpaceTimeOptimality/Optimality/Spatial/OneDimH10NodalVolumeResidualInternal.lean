module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalApproximationInternal

/-! Pairing any volume residual with the error of the actual nodal
interpolant on an arbitrary spatial forest. Each cell keeps its own width. -/

public section

open Set MeasureTheory Classical
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0<n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}}
  [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

private theorem cellPairing {a b : ℝ} (f g : ℝ→ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    |∫ t in Ioo a b,f t*g t|≤Real.sqrt (∫ t in Ioo a b,(f t)^2)*Real.sqrt (∫ t in Ioo a b,(g t)^2) := by
  let F := hf.toLp f
  let G := hg.toLp g
  have eqI : ⟪F,G⟫_ℝ=∫ t in Ioo a b,f t*g t := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t h1 h2
    change F t=f t at h1
    change G t=g t at h2
    rw [h1,h2,Real.inner_apply,mul_comm]
  have en (s : ℝ→ℝ) (h : MemLp s 2 (volume.restrict (Ioo a b))) :
      Real.sqrt (∫ t in Ioo a b,(s t)^2)=‖h.toLp s‖ := by
    have e := heatLoadSlab_norm_sq_integral_internal a b (h.toLp s)
    simp only [Real.norm_eq_abs,sq_abs] at e
    have he := integral_congr_ae (h.coeFn_toLp.mono (fun t ht => congrArg (·^2) ht))
    rw [he] at e
    rw [e,Real.sqrt_sq (norm_nonneg _)]
  rw [← eqI,en _ hf,en _ hg]
  exact abs_real_inner_le_norm F G

/-- The same nodal interpolant works simultaneously for every volume
residual. The dual bound has constant two for arbitrary adjacent widths. -/
theorem OneDimForestMesh.exists_nodalFE_volumeResidual_internal (M : OneDimForestMesh D roots)
    (p : {q : ℕ // 1≤q}) (u : SpatialH10 n₁ D.openDomain) :
    ∃ (v : SpatialH10 n₁ D.openDomain) (e : ℝ→ℝ), v∈oneDimConformingFESpace D roots p M ∧
      ContinuousOn e (Icc D.left D.right) ∧
      D.h10CoordinateValueInternal (u-v) =ᵐ[volume.restrict (Ioo D.left D.right)] e ∧
      (∀ c : M.cells.toFinset,e c.val.left=0 ∧ e c.val.right=0) ∧
      ∀ r : Lp ℝ 2 (volume.restrict (Ioo D.left D.right)),
      let d := D.h10CoordinateValueInternal (u-v)
      |∫ t in Ioo D.left D.right,r t*d t|≤
        2*Real.sqrt (∑ c : M.cells.toFinset,(c.val.right-c.val.left)^2*
          ∫ t in Ioo c.val.left c.val.right,(r t:ℝ)^2)*‖u‖ := by
  classical
  obtain ⟨v,w,z,hv,hwc,hzc,hw,hz,hcell⟩ := M.exists_nodalFE_cellEstimates_internal p u
  have hd : ⇑(D.h10CoordinateValueInternal (u-v)) =ᵐ[volume.restrict (Ioo D.left D.right)] (fun t => w t-z t) := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (hw.sub hz)
  refine ⟨v,(fun t => w t-z t),hv,hwc.continuousOn.sub hzc,hd,?_,?_⟩
  · intro c
    have left := (hcell c).1 c.val.left ⟨le_rfl,c.val.left_lt_right.le⟩
    have right := (hcell c).1 c.val.right ⟨c.val.left_lt_right.le,le_rfl⟩
    simp only [oneDimEndpointInterpolant_left] at left
    rw [oneDimEndpointInterpolant_right _ _ c.val.left_lt_right] at right
    exact ⟨sub_eq_zero.mpr left.symm,sub_eq_zero.mpr right.symm⟩
  intro r d
  let g := D.h10CoordinateDerivativeInternal u
  let width := fun c : M.cells.toFinset => c.val.right-c.val.left
  let cell := fun c : M.cells.toFinset => Ioo c.val.left c.val.right
  let E := fun c : M.cells.toFinset => width c^2*∫ t in cell c,(r t:ℝ)^2
  let G := fun c : M.cells.toFinset => ∫ t in cell c,(g t:ℝ)^2
  have hE c : 0≤E c := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hG c : 0≤G c := integral_nonneg fun _ => sq_nonneg _
  have sub c : volume.restrict (cell c)≤volume.restrict (Ioo D.left D.right) := by
    obtain ⟨hl,hr⟩ := M.cell_inside c.val (List.mem_toFinset.mp c.property)
    exact Measure.restrict_mono_set volume (Ioo_subset_Ioo hl hr)
  have paired c : |∫ t in cell c,r t*d t|≤2*(Real.sqrt (E c)*Real.sqrt (G c)) := by
    have e := (hcell c).2
    rw [intervalIntegral.integral_of_le c.val.left_lt_right.le,intervalIntegral.integral_of_le c.val.left_lt_right.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at e
    have he := integral_congr_ae ((hd.filter_mono (ae_mono (sub c))).mono fun t ht => congrArg (·^2) ht)
    have ed : (∫ t in cell c,(d t:ℝ)^2)≤(2*width c*Real.sqrt (G c))^2 := by
      rw [he,mul_pow,mul_pow,Real.sq_sqrt (hG c)]
      exact e.trans_eq (by dsimp only [width,G,g,cell]; ring)
    have hn : 0≤width c := sub_nonneg.mpr c.val.left_lt_right.le
    have hval := (Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg (by norm_num) hn) (Real.sqrt_nonneg _),ed⟩)
    have h := cellPairing (r:ℝ→ℝ) (d:ℝ→ℝ) ((Lp.memLp r).mono_measure (sub c)) ((Lp.memLp d).mono_measure (sub c))
    refine h.trans ((mul_le_mul_of_nonneg_left hval (Real.sqrt_nonneg _)).trans_eq ?_)
    dsimp only [E,cell]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn]
    ring
  have gi : Integrable (fun t => (g t:ℝ)^2) (volume.restrict (Ioo D.left D.right)) := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp g).integrable_norm_pow (by decide : 2≠0)
  have gi' : (∑ c,G c)=‖u‖^2 := by
    rw [show (∑ c,G c)=_ from M.sum_realCellIntegral_internal _ gi]
    have eg := heatLoadSlab_norm_sq_integral_internal D.left D.right g
    have hgn : ‖g‖=‖u‖ := D.dirichletCoordinateGradient_norm_internal u
    simpa only [Real.norm_eq_abs,sq_abs,hgn] using eg
  have ri := (Lp.memLp r).integrable_mul (Lp.memLp d)
  rw [← M.sum_realCellIntegral_internal (fun t => r t*d t) ri]
  calc
    _ ≤ ∑ c : M.cells.toFinset,|∫ t in cell c,r t*d t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c,2*(Real.sqrt (E c)*Real.sqrt (G c)) := Finset.sum_le_sum fun c _ => paired c
    _ ≤ 2*(Real.sqrt (∑ c,E c)*Real.sqrt (∑ c,G c)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ hE hG) (by norm_num)
    _ = _ := by rw [gi',Real.sqrt_sq (norm_nonneg _)]; ring

end SpaceTimeOptimality.Optimality
