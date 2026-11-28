module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalFiniteElementInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! Uniform physical L² approximation by the actual nodal interpolant
on arbitrary ungraded one-dimensional space meshes. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0<n})
variable {D : SpatialInterval} {roots : {q : ℕ // 0<q}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "V" => SpatialH10 n₁ D.openDomain

/-- Every physical energy field admits a conforming interpolant with L²
error at most twice the maximal leaf width times its actual energy norm.
This is uniform over all degrees p≥1, roots and adjacent mesh ratios. -/
theorem OneDimForestMesh.exists_fe_value_approximation_internal
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1≤q}) (H : ℝ) (hH : 0≤H)
    (hsize : ∀ c∈M.cells,c.right-c.left≤H) (u : V) :
    ∃ v∈oneDimConformingFESpace D roots p M, ‖u.value.val-v.value.val‖≤2*H*‖u‖ := by
  classical
  obtain ⟨v,w,z,hv,hw,hz,hwu,hzv,hcell⟩ := M.exists_nodalFE_cellEstimates_internal p u
  refine ⟨v,hv,?_⟩
  let d := D.h10CoordinateValueInternal u-D.h10CoordinateValueInternal v
  let g := D.h10CoordinateDerivativeInternal u
  have dnorm : ‖d‖=‖u.value.val-v.value.val‖ := by
    let U : Lp ℝ 2 (volume.restrict (D.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val
    let W : Lp ℝ 2 (volume.restrict (D.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := v.value.val
    change ‖D.coordinatePullbackInternal U-D.coordinatePullbackInternal W‖=‖U-W‖
    rw [← map_sub,D.coordinatePullbackInternal.norm_map]
  have gnorm : ‖g‖=‖u‖ := D.dirichletCoordinateGradient_norm_internal u
  let μ' := volume.restrict (Ioo D.left D.right)
  have di : Integrable (fun t => (d t : ℝ)^2) μ' := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp d).integrable_norm_pow (by decide : 2≠0)
  have gi : Integrable (fun t => (g t : ℝ)^2) μ' := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp g).integrable_norm_pow (by decide : 2≠0)
  have hd : ⇑d =ᵐ[μ'] fun t => w t-z t := by
    filter_upwards [Lp.coeFn_sub (D.h10CoordinateValueInternal u) (D.h10CoordinateValueInternal v),hwu,hzv] with t ht hw' hz'
    exact ht.trans (congrArg₂ (·-·) hw' hz')
  have localBound (c : M.cells.toFinset) :
      (∫ t in Ioo c.val.left c.val.right,(d t:ℝ)^2)≤4*H^2*∫ t in Ioo c.val.left c.val.right,(g t:ℝ)^2 := by
    obtain ⟨hl,hr⟩ := M.cell_inside c.val (List.mem_toFinset.mp c.property)
    have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hl hr)
    have he := integral_congr_ae ((hd.filter_mono (ae_mono hμ)).mono fun t ht => congrArg (·^2) ht)
    rw [he]
    have hc := (hcell c).2
    rw [intervalIntegral.integral_of_le c.val.left_lt_right.le,intervalIntegral.integral_of_le c.val.left_lt_right.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr c.val.left_lt_right.le) (hsize _ (List.mem_toFinset.mp c.property)) 2) (by norm_num))
      (integral_nonneg (fun _ => sq_nonneg _)))
  have htot := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => localBound c)
  rw [M.sum_realCellIntegral_internal _ di,← Finset.mul_sum,M.sum_realCellIntegral_internal _ gi] at htot
  have hdI := heatLoadSlab_norm_sq_integral_internal D.left D.right d
  have hgI := heatLoadSlab_norm_sq_integral_internal D.left D.right g
  simp only [Real.norm_eq_abs,sq_abs] at hdI hgI
  change (∫ t in Ioo D.left D.right,(d t:ℝ)^2)≤4*H^2*∫ t in Ioo D.left D.right,(g t:ℝ)^2 at htot
  rw [hdI,hgI,gnorm,dnorm] at htot
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hH) (norm_nonneg _))).mp
    (htot.trans_eq (by ring))

end SpaceTimeOptimality.Optimality
