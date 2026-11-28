module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationProjectorInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchOverlayEnergyInternal

/-! The source's summed (sp-a) estimate for the actual spatial
projectors along a physical time path. -/

public section

open MeasureTheory Set Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]

private theorem gradient_sum_le_density (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q})
    (z : SpatialH10 n₁ D.openDomain) (f : SpatialL2 n₁ D.openDomain) :
    (∑ c : M.cells.toFinset,let r := oneDimSearchGradientRestrictionInternal M ⟨c.val,List.mem_toFinset.mp c.property⟩ z
        ‖r-c.val.searchCellProjectorInternal p.val true r‖^2)≤
      oneDimSearchForestDensityInternal p (oneDimSearchGlobalGradientInternal z) f M := by
  unfold oneDimSearchForestDensityInternal
  rw [← Finset.sum_coe_sort M.cells.toFinset (oneDimSearchCellDensityInternal D p (oneDimSearchGlobalGradientInternal z) f)]
  apply Finset.sum_le_sum
  intro c _
  let a : {s // s∈M.cells} := ⟨c.val,List.mem_toFinset.mp c.property⟩
  have ha := (c.val.oneDimClosedCell_subset_iff_endpoints D).mpr (M.cell_inside c.val a.property)
  rw [oneDimSearchCellDensityInternal,dite_eq_left ha,oneDimSearchCell_restriction_eq_internal M a ha]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Sum of the actual projection errors on all physical time slabs.
The same coefficient bounds every spatial H¹ projector used by the
chosen time path. The data term is the full physical price on its
individual core forests. -/
theorem oneDimDirichletProjector_slabPrice_internal {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q})
    (C : ℝ) (hC : 0≤C)
    (hstab : ∀ i (u : SpatialH10 n₁ D.openDomain),‖oneDimSpatialH10Projection D roots p (M i) u‖≤C*‖u‖)
    (w z : Lp (SpatialH10 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val))) :
    (∑ i,∫ t in I.slab i,‖w t - oneDimSpatialH10Projection D roots p (M i) (w t)‖^2) ≤
      2*(1+C)^2*(‖w-z‖^2+∑ i,oneDimSearchForestPriceInternal p z f (I.slab i) (M i)) := by
  let d (t : ℝ) := w t-z t
  let E (i : Fin I.slabCount) (t : ℝ) := oneDimSearchForestDensityInternal p (oneDimSearchGlobalGradientInternal (z t)) (f t) (M i)
  let A := 2*(1+C)^2
  have hA : 0≤A := mul_nonneg (by norm_num) (sq_nonneg _)
  have hμ i : volume.restrict (I.slab i)≤volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  have hdef i : ⇑(w-z)=ᵐ[volume.restrict (I.slab i)] d := (Lp.coeFn_sub w z).filter_mono (ae_mono (hμ i))
  have hnorm : (∑ i,∫ t in I.slab i,‖d t‖^2)=‖w-z‖^2 := by
    refine Eq.trans ?_ (I.sum_slab_energy_of_ae_internal (w-z) (fun _ => d) hdef)
    exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_of_le (f:=fun t => ‖d t‖^2) (I.cut_strictMono i.castSucc_lt_succ).le).symm
  have hterm (i : Fin I.slabCount) : (∫ t in I.slab i,‖w t-oneDimSpatialH10Projection D roots p (M i) (w t)‖^2) ≤
      A*((∫ t in I.slab i,‖d t‖^2)+∫ t in I.slab i,E i t) := by
    let P := ((M i).dirichletSpatialProjectorLinearInternal p).mkContinuous C (hstab i)
    let L := (ContinuousLinearMap.id ℝ (SpatialH10 n₁ D.openDomain))-P
    have hlhs := ((L.comp_memLp w).mono_measure (hμ i)).integrable_norm_pow (p:=2) (by decide)
    have hd := (((Lp.memLp w).sub (Lp.memLp z)).mono_measure (hμ i)).integrable_norm_pow (p:=2) (by decide)
    have he := (oneDimSearchForestDensity_integrable_internal p z f (M i)).mono_measure (hμ i)
    have hright : IntegrableOn (fun t => ‖d t‖^2+E i t) (I.slab i) :=
      hd.add he
    rw [← integral_add (f:=fun t => ‖d t‖^2) (g:=E i) hd he,← integral_const_mul]
    apply integral_mono hlhs (hright.const_mul A)
    intro t
    let n := ∑ c : (M i).cells.toFinset,let r := oneDimSearchGradientRestrictionInternal (M i) ⟨c.val,List.mem_toFinset.mp c.property⟩ (z t)
      ‖r-c.val.searchCellProjectorInternal p.val true r‖^2
    have hn : 0≤n := Finset.sum_nonneg fun c _ => sq_nonneg _
    have h := (M i).dirichletProjectorError_le_localGradient_internal p C hC (hstab i) (w t) (z t)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    change _≤((1+C)*(‖d t‖+Real.sqrt n))^2 at h2
    rw [mul_pow] at h2
    have hsum : (‖d t‖+Real.sqrt n)^2≤2*(‖d t‖^2+n) := by
      nlinarith only [sq_nonneg (‖d t‖-Real.sqrt n),Real.sq_sqrt hn]
    have hE : n≤E i t := gradient_sum_le_density (M i) p (z t) (f t)
    exact (h2.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))).trans
      ((show (1+C)^2*(2*(‖d t‖^2+n))=A*(‖d t‖^2+n) by dsimp only [A]; ring).le.trans
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hE) hA))
  refine (Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hnorm]
  rfl

/-- The square-root form of the source estimate (sp-a). -/
theorem oneDimDirichletProjector_slabPrice_sqrt_internal {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q})
    (C : ℝ) (hC : 0≤C)
    (hstab : ∀ i (u : SpatialH10 n₁ D.openDomain),‖oneDimSpatialH10Projection D roots p (M i) u‖≤C*‖u‖)
    (w z : Lp (SpatialH10 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val))) :
    Real.sqrt (∑ i,∫ t in I.slab i,‖w t - oneDimSpatialH10Projection D roots p (M i) (w t)‖^2) ≤
      Real.sqrt 2*(1+C)*(‖w-z‖+Real.sqrt (∑ i,oneDimSearchForestPriceInternal p z f (I.slab i) (M i))) := by
  let e := ∑ i,oneDimSearchForestPriceInternal p z f (I.slab i) (M i)
  have he : 0≤e := by
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg
    intro t
    exact Finset.sum_nonneg fun c _ => oneDimSearchCellDensity_nonneg_internal p _ _ c
  have hc : 0≤1+C := by linarith
  have h := oneDimDirichletProjector_slabPrice_internal I M p C hC hstab w z f
  have hs : ‖w-z‖^2+e≤(‖w-z‖+Real.sqrt e)^2 := by
    nlinarith only [Real.sq_sqrt he,mul_nonneg (norm_nonneg (w-z)) (Real.sqrt_nonneg e)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),h.trans ?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (sq_nonneg _))

end SpaceTimeOptimality.Optimality
