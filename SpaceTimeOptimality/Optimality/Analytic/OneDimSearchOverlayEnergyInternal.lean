module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalComparisonDensityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatComparisonTimePartitionIntegralInternal

/-! Total physical search energy on a forest associated with a coarse time slab. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0 < d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)


/-- The manuscript's untruncated spatial price on a physical time
region, with the actual gradient field and original load. -/
noncomputable def oneDimSearchForestPriceInternal (p : {q : ℕ // 1 ≤ q}) (x : Lp (SpatialH10 n₁ Ω) 2 μT) (f : Lp (SpatialL2 n₁ Ω) 2 μT) (I : Set ℝ) (M : OneDimForestMesh domain roots) : ℝ :=
  ∫ t in I,oneDimSearchForestDensityInternal p (oneDimSearchGlobalGradientInternal (x t)) (f t) M

/-- On every fine slab and supported spatial cell the integral of the
cell density is the search algorithm's actual untruncated weight. -/
theorem oneDimSearchCellDensity_integral_eq_physicalSearchWeight_internal (p : {q : ℕ // 1 ≤ q}) (f : Lp (SpatialL2 n₁ Ω) 2 μT) (F : OneDimSpaceTimeMesh domain roots T)
    (k : {q : ℕ // 2 ≤ q}) (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k)
    (j : Fin F.time.slabCount) (c : SpatialInterval) (hc : c.oneDimClosedCell⊆domain.oneDimClosedCell) :
    (∫ t in F.time.slab j,oneDimSearchCellDensityInternal domain p (oneDimSearchGlobalGradientInternal (u.val.val t)) (f t) c)=
      (oneDimPhysicalSearchWeightInternal F p k u f j c : ℝ) := by
  obtain ⟨hg,hf,h⟩ := oneDimPhysicalSearchWeightInternal_eq F p k u f j c hc
  rw [h,← integral_const_mul,← integral_add hg (hf.const_mul ((volume c.oneDimClosedCell).toReal^2))]
  simp only [oneDimSearchCellDensityInternal,dite_eq_left hc]
  rfl

/-- For Q's original spatial fibers the forest prices give exactly the
sum of both physical projection errors over all the comparison prisms. -/
theorem oneDimSearchForestPrice_sum_eq_prism_internal (p : {q : ℕ // 1 ≤ q}) (x : Lp (SpatialH10 n₁ Ω) 2 μT) (f : Lp (SpatialL2 n₁ Ω) 2 μT) (Q : OneDimSpaceTimeMesh domain roots T) :
    (∑ i : Fin Q.time.slabCount,oneDimSearchForestPriceInternal p x f (Q.time.slab i) (Q.spatial i))=
      ∑ q : Q.PrismTag,oneDimSearchPrismComparisonEnergyInternal Q p x f q := by
  classical
  let d (c : SpatialInterval) (t : ℝ) := oneDimSearchCellDensityInternal domain p
    (oneDimSearchGlobalGradientInternal (x t)) (f t) c
  let W (i : Fin Q.time.slabCount) (c : {s : SpatialInterval // s∈(Q.spatial i).cells}) := ∫ t in Q.time.slab i,d c.val t
  have hμ (i) : volume.restrict (Q.time.slab i)≤μT := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
    exact heatTimeSlabMeasure_le_global_internal T Q.time i
  have hcell (i) : oneDimSearchForestPriceInternal p x f (Q.time.slab i) (Q.spatial i) =
      ∑ c : (Q.spatial i).cells.toFinset,W i ⟨c.val,List.mem_toFinset.mp c.property⟩ := by
    change (∫ t in Q.time.slab i, ∑ c∈(Q.spatial i).cells.toFinset,d c t)=∑ c : (Q.spatial i).cells.toFinset,∫ t in Q.time.slab i,d c.val t
    rw [Finset.sum_coe_sort (Q.spatial i).cells.toFinset (fun c => ∫ t in Q.time.slab i,d c t),integral_finsetSum (f:=d) _ (fun c _ => (oneDimSearchCellDensity_integrable_internal p x f c).mono_measure (hμ i))]
  have hprism (q : Q.PrismTag) : W q.1 (Q.cellAtPrismTagInternal q)=oneDimSearchPrismComparisonEnergyInternal Q p x f q := by
    let c := Q.cellAtPrismTagInternal q
    have hc := (c.val.oneDimClosedCell_subset_iff_endpoints domain).mpr ((Q.spatial q.1).cell_inside c.val c.property)
    change (∫ t in Q.time.slab q.1,d c.val t)=_
    simp only [d,oneDimSearchCellDensityInternal,dite_eq_left hc,oneDimSearchCell_restriction_eq_internal (Q.spatial q.1) c hc]
    rfl
  simp_rw [← hprism]
  rw [Q.sum_prismTags_eq_cellSum_internal W]
  exact Finset.sum_congr rfl fun i _ => hcell i

/-- Overlaying the spatial fibers within each coarse time interval can
only lower the total true projection error. Q and the mesh of the
global input field may have unrelated time cuts. -/
theorem oneDimSearchForestPrice_regrouped_le_prism_internal (p : {q : ℕ // 1 ≤ q}) (x : Lp (SpatialH10 n₁ Ω) 2 μT) (f : Lp (SpatialL2 n₁ Ω) 2 μT) (Q : OneDimSpaceTimeMesh domain roots T)
    (C : TimePartition T) (hcover : ∀ j : Fin Q.time.slabCount,∃ i : Fin C.slabCount,Q.time.slab j⊆C.slab i)
    (S : Fin C.slabCount → OneDimForestMesh domain roots)
    (href : ∀ i j,Q.time.slab j⊆C.slab i → (Q.spatial j).Refines (S i)) :
    (∑ i : Fin C.slabCount,oneDimSearchForestPriceInternal p x f (C.slab i) (S i))≤
      ∑ q : Q.PrismTag,oneDimSearchPrismComparisonEnergyInternal Q p x f q := by
  classical
  let parent j := (hcover j).choose
  have hp j : Q.time.slab j⊆C.slab (parent j) := (hcover j).choose_spec
  let g (i : Fin C.slabCount) (t : ℝ) := oneDimSearchForestDensityInternal p (oneDimSearchGlobalGradientInternal (x t)) (f t) (S i)
  rw [← oneDimSearchForestPrice_sum_eq_prism_internal p x f Q]
  change (∑ i,∫ t in C.slab i,g i t)≤_
  rw [C.sum_integral_subordinate_internal Q.time parent hp g (fun i => oneDimSearchForestDensity_integrable_internal p x f (S i))]
  apply Finset.sum_le_sum
  intro j _
  have hμ : volume.restrict (Q.time.slab j)≤μT := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time j]
    exact heatTimeSlabMeasure_le_global_internal T Q.time j
  exact integral_mono ((oneDimSearchForestDensity_integrable_internal p x f (S (parent j))).mono_measure hμ)
    ((oneDimSearchForestDensity_integrable_internal p x f (Q.spatial j)).mono_measure hμ)
    (fun t => oneDimSearchForestDensity_mono_internal p _ _ (href _ _ (hp j)))

end SpaceTimeOptimality.Optimality
