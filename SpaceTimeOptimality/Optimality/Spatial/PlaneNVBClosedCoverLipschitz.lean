module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! Gluing Lipschitz functions on finite closed covers in the physical plane. -/

public section

open Set Metric Filter

open scoped Topology

namespace SpaceTimeOptimality.Optimality

/-- A real function on the plane that is Lipschitz with a common constant on
each member of a finite closed cover is globally Lipschitz with that constant. -/
theorem plane_lipschitz_of_finite_closed_cover {ι : Type*} [Finite ι]
    (A : ι → Set NVBPlane) (hc : ∀ i, IsClosed (A i)) (cover : ∀ x, ∃ i, x ∈ A i)
    (K : NNReal) (f : NVBPlane → ℝ) (lip : ∀ i,LipschitzOnWith K f (A i)) :
    LipschitzWith K f := by
  have near (x : NVBPlane) : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ K.val*dist y x := by
    have nearby (i) : ∀ᶠ y in 𝓝 x, y ∈ A i → x ∈ A i := by
      by_cases h : x ∈ A i
      · exact Eventually.of_forall fun _ _ => h
      · have out : ∀ᶠ y in 𝓝 x, y ∉ A i := (hc i).isOpen_compl.mem_nhds h
        exact out.mono fun _ hy h' => (hy h').elim
    filter_upwards [eventually_all.mpr nearby] with y hy
    obtain ⟨i,hi⟩ := cover y
    exact (lip i).dist_le_mul _ hi _ (hy i hi)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => by
    rw [Metric.continuousAt_iff']
    intro ε hε
    have ct : Continuous (fun y : NVBPlane => K.val * dist y x) := continuous_const.mul (continuous_id.dist continuous_const)
    have tends := ct.tendsto x
    simp only [dist_self,mul_zero] at tends
    filter_upwards [near x,tends.eventually_lt_const hε]
      with y hy ht using hy.trans_lt ht
  have along (a b : NVBPlane) : f b - f a ≤ K.val * dist a b := by
    let l := AffineMap.lineMap (k:=ℝ) a b
    let C := K.val*dist a b
    have lc : Continuous l := (lipschitzWith_lineMap a b).continuous
    have hB (t : ℝ) : HasDerivAt (fun s : ℝ => f a + C*s) C t := by
      simpa using ((hasDerivAt_id t).const_mul C).const_add (f a)
    have lim (t : ℝ) (r : ℝ) (hr : C<r) : ∃ᶠ w in 𝓝[>] t, slope (f ∘ l) t w < r := by
      apply Eventually.frequently
      have hk := ((lc.continuousAt (x:=t)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi t))).eventually (near (l t))
      filter_upwards [hk,self_mem_nhdsWithin] with w hw tw
      change t<w at tw
      change dist (f (l w)) (f (l t)) ≤ K.val * dist (l w) (l t) at hw
      rw [dist_lineMap_lineMap,Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr tw)] at hw
      rw [slope_def_field]
      apply lt_of_le_of_lt ((div_le_iff₀ (sub_pos.mpr tw)).mpr ?_) hr
      exact (le_abs_self _).trans (hw.trans_eq (by dsimp [C]; ring))
    have H := image_le_of_liminf_slope_right_le_deriv_boundary (a:=(0:ℝ)) (b:=1)
      (f:=f ∘ l) (B:= fun s => f a+C*s) (B':=fun _ => C) (cf.comp lc).continuousOn
      (by simp [l]) (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun t _ => (hB t).hasDerivWithinAt) (fun t _ => lim t)
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    simpa [l,C,sub_le_iff_le_add,add_comm] using H
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,abs_le]
  change -(K.val * dist a b) ≤ f a-f b ∧ f a-f b ≤ K.val*dist a b
  exact ⟨by linarith only [along a b], by simpa only [dist_comm b a] using along b a⟩

end SpaceTimeOptimality.Optimality
