module

public import SpaceTimeOptimality.Optimality.Analytic.HasSlabLoadDerivative

public import SpaceTimeOptimality.Optimality.Analytic.HeatSlabLoadDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotCLM
public import SpaceTimeOptimality.Optimality.Spatial.OneDimOpenDomainBoundedInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeRefinementPropertiesInternal

/-! Initial-slab H¹(V*) load regularity gives a canonical derivative on each
actual refined interval, including intervals with a nonzero left endpoint. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The continuous representative and the original L² representatives may vary
between witnesses. The derivative class on a child slab is unique. -/
theorem HasSlabLoadDerivativeInternal.existsUnique_on_subinterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℝ → E} {a b c d : ℝ} {g : Lp E 2 (volume.restrict (Ioo a b))}
    (h : HasSlabLoadDerivativeInternal v a b g) (hleft : a ≤ c) (hcd : c < d) (hright : d ≤ b) :
    ∃! w, HasSlabLoadDerivativeInternal v c d w := by
  obtain ⟨F,hc,hF,hinc⟩ := h
  obtain ⟨w,hw,_⟩ := heatSlab_existsUnique_derivative_on_subinterval hleft hcd hright g F hinc
  have hFv := hF.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hleft hright)))
  refine ⟨w, ⟨F,hc.mono (Icc_subset_Icc hleft hright),hFv,hw⟩, ?_⟩
  rintro w' ⟨G,_,hG,hGinc⟩
  exact heatSlab_derivative_eq_of_ae_eq_primitives hcd w' w G F (hG.trans hFv.symm)
    (hGinc c ⟨le_rfl, hcd.le⟩) (hw c ⟨le_rfl, hcd.le⟩)

/-- For every reachable one-dimensional mesh, the actual H-valued model
load, interpreted in V* by the spatial pivot, has a unique L² derivative on
each of its slabs if it is H¹(V*) on each initial slab. -/
theorem oneDimLoadDerivative_existsUnique_on_reachable_slab
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (k : {q : ℕ // 2 ≤ q})
    (Q₀ Q : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ : Q₀.Reachable k Q)
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    letI : CompleteSpace (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) := by
      unfold SpatialH10Dual
      infer_instance
    let v := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1, by decide⟩ domain.openDomain (load t)
    (∀ j : Fin Q₀.time.slabCount, ∃ g,
      HasSlabLoadDerivativeInternal v (Q₀.time.cut j.castSucc) (Q₀.time.cut j.succ) g) →
    ∀ i : Fin Q.time.slabCount, ∃! g,
      HasSlabLoadDerivativeInternal v (Q.time.cut i.castSucc) (Q.time.cut i.succ) g := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  intro v hreg i
  letI : CompleteSpace (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) := by
    unfold SpatialH10Dual
    infer_instance
  obtain ⟨j,hs,_⟩ := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k Q₀ Q hQ).2 i
  have hlt := Q.time.cut_strictMono i.castSucc_lt_succ
  obtain ⟨hright,hleft⟩ := (Ioc_subset_Ioc_iff hlt).mp hs
  obtain ⟨g,hg⟩ := hreg j
  exact hg.existsUnique_on_subinterval hleft hlt hright

end SpaceTimeOptimality.Optimality
