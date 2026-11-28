module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10IntervalPrimitiveInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimEndpointInterpolationEstimateInternal

/-! Cellwise nodal estimates for the actual energy space, on arbitrary
physical cells without restrictions on neighboring meshes. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- One common continuous representative of each H¹₀ field supplies all
nodal interpolants, for every subcell of the spatial domain simultaneously.
The derivative energy constant is one and the squared L² error constant
is four, also on the coarser reduced mesh used at an outgoing time node. -/
theorem SpatialInterval.h10_exists_nodalEstimates_internal (D : SpatialInterval)
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (u : SpatialH10 ⟨1,by decide⟩ D.openDomain) :
    let g := D.h10CoordinateDerivativeInternal u
    ∃ v : ℝ → ℝ, Continuous v ∧ v D.left=0 ∧ v D.right=0 ∧
      D.h10CoordinateValueInternal u =ᵐ[volume.restrict (Ioo D.left D.right)] v ∧
      ∀ a b, D.left≤a → a<b → b≤D.right →
        (v b-v a=∫ t in a..b, (g t : ℝ)) ∧
        (∫ t in a..b, (deriv (oneDimEndpointInterpolant a b v) t)^2)≤∫ t in a..b, (g t : ℝ)^2 ∧
        (∫ t in a..b, (v t-oneDimEndpointInterpolant a b v t)^2)≤4*(b-a)^2*(∫ t in a..b, (g t : ℝ)^2) := by
  intro g
  obtain ⟨w,hw,hl,hr,hae,hFTC⟩ := D.h10_exists_coordinatePrimitive_internal u
  let clamp := fun t : ℝ => max D.left (min t D.right)
  have hcl (t : ℝ) : clamp t∈Icc D.left D.right :=
    ⟨le_max_left ..,max_le D.left_lt_right.le (min_le_right ..)⟩
  have hfix {t : ℝ} (ht : t∈Icc D.left D.right) : clamp t=t := by
    simp [clamp,min_eq_left ht.2,max_eq_right ht.1]
  let v := w ∘ clamp
  have hc : Continuous v := hw.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hcl
  have hv {t : ℝ} (ht : t∈Icc D.left D.right) : v t=w t := congrArg w (hfix ht)
  refine ⟨v,hc,(hv ⟨le_rfl,D.left_lt_right.le⟩).trans hl,(hv ⟨D.left_lt_right.le,le_rfl⟩).trans hr,?_,?_⟩
  · filter_upwards [hae,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=D.left) (b:=D.right))] with t he ht
    exact he.trans (hv ⟨ht.1.le,ht.2.le⟩).symm
  · intro a b ha hab hb
    have hloc : volume.restrict (Ioc a b)≤volume.restrict (Ioo D.left D.right) :=
      restrict_Ioo_eq_restrict_Ioc.symm.le.trans (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb))
    have hftc (t : ℝ) (ht : t∈Icc a b) : v t-v a=∫ s in a..t, (g s : ℝ) := by
      rw [hv ⟨ha.trans ht.1,ht.2.trans hb⟩,hv ⟨ha,hab.le.trans hb⟩]
      exact hFTC a t ha ht.1 (ht.2.trans hb)
    have hg := (Lp.memLp g).mono_measure hloc
    have hab' := hftc b ⟨hab.le,le_rfl⟩
    exact ⟨hab',oneDimEndpointInterpolant_deriv_sq_integral_le a b hab v g hg hab',
      oneDimEndpointError_sq_integral_le a b hab v g hc.measurable hg hftc⟩

end SpaceTimeOptimality.Optimality
