module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionCutoffInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGeometryInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunction
public import Mathlib.Analysis.Calculus.AddTorsor.Coord
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth compactly supported approximants inside a physical triangle
for the zero extension of its cubic-bubble test. -/

@[expose] public section

open Set Filter Affine TopologicalSpace
open scoped Topology ContDiff

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem cellBubble_smooth_internal (t : TwoDimNVBTriangle) : ContDiff ℝ (⊤ : ℕ∞) t.cellBubbleInternal :=
  contDiff_prod fun i _ => (contDiff_barycentric_coord t.facetBasisInternal i).of_le (by simp)

theorem cellBubble_pos_interior_internal (t : TwoDimNVBTriangle) (x : NVBPlane) (h : x∈interior t.triangle.closedInterior) :
    0<t.cellBubbleInternal x := by
  rw [← t.triangle.convexHull_eq_closedInterior] at h
  change x∈interior (convexHull ℝ (range t.facetBasisInternal)) at h
  rw [t.facetBasisInternal.interior_convexHull] at h
  exact Finset.prod_pos fun i _ => h i

theorem cellBubble_zero_frontier_internal (t : TwoDimNVBTriangle) (x : NVBPlane) (h : x∈frontier t.triangle.closedInterior) :
    t.cellBubbleInternal x=0 := by
  rw [t.triangle.isClosed_closedInterior.frontier_eq] at h
  obtain ⟨hx,hn⟩ := h
  have he : interior t.triangle.closedInterior={y | ∀ i,0<t.facetBasisInternal.coord i y} :=
    (congrArg interior t.triangle.convexHull_eq_closedInterior.symm).trans t.facetBasisInternal.interior_convexHull
  rw [he] at hn
  change ¬∀ i,0<t.facetBasisInternal.coord i x at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have hs : t.triangle.closedInterior={y | ∀ i,0≤t.facetBasisInternal.coord i y} :=
    t.triangle.convexHull_eq_closedInterior.symm.trans t.facetBasisInternal.convexHull_eq_nonneg_coord
  rw [hs] at hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm (le_of_not_gt hi) (hx i))

noncomputable def cellBubbleCompactApproxInternal (t : TwoDimNVBTriangle) (n : ℕ) (f : NVBPlane→ℝ) : NVBPlane→ℝ :=
  t.triangle.closedInterior.indicator (fun x => planeNVBCellBubbleCutoffInternal n (t.cellBubbleInternal x)*f x)

theorem cellBubbleCompactApprox_support_internal (t : TwoDimNVBTriangle) (n : ℕ) (f : NVBPlane→ℝ) :
    tsupport (t.cellBubbleCompactApproxInternal n f)⊆
      t.triangle.closedInterior∩{x | 1≤((n:ℝ)+1)*t.cellBubbleInternal x} := by
  apply closure_minimal _ (t.triangle.isClosed_closedInterior.inter
    (isClosed_le continuous_const (continuous_const.mul t.cellBubble_continuous_internal)))
  intro x hx
  have hK : x∈t.triangle.closedInterior := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  refine ⟨hK,?_⟩
  change 1 ≤ ((n:ℝ)+1)*t.cellBubbleInternal x
  by_contra! h
  apply hx
  change t.triangle.closedInterior.indicator _ x=0
  rw [indicator_of_mem hK,planeNVBCellBubbleCutoff_zero_internal n _ h.le,zero_mul]

theorem cellBubbleCompactApprox_local_internal (t : TwoDimNVBTriangle) (n : ℕ) (f : NVBPlane→ℝ) (x : NVBPlane) :
    (x∈interior t.triangle.closedInterior →
      t.cellBubbleCompactApproxInternal n f=ᶠ[𝓝 x] fun y => planeNVBCellBubbleCutoffInternal n (t.cellBubbleInternal y)*f y) ∧
    (x∉interior t.triangle.closedInterior → t.cellBubbleCompactApproxInternal n f=ᶠ[𝓝 x] 0) := by
  constructor
  · intro hx
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact indicator_of_mem (interior_subset hy) _
  · intro hx
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hin
    obtain ⟨hK,hpos⟩ := t.cellBubbleCompactApprox_support_internal n f hin
    have hb := t.cellBubble_zero_frontier_internal x (t.triangle.isClosed_closedInterior.frontier_eq.symm ▸ (show x∈t.triangle.closedInterior\interior t.triangle.closedInterior from ⟨hK,hx⟩))
    change 1 ≤ ((n:ℝ)+1)*t.cellBubbleInternal x at hpos
    rw [hb,mul_zero] at hpos
    norm_num at hpos

theorem cellBubbleCompactApprox_test_internal (t : TwoDimNVBTriangle) (n : ℕ) (f : NVBPlane→ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (Ω : Opens NVBPlane) (hΩ : interior t.triangle.closedInterior⊆Ω) :
    ∃ φ : TestFunction Ω ℝ ⊤,⇑φ=t.cellBubbleCompactApproxInternal n f := by
  let g := t.cellBubbleCompactApproxInternal n f
  have hs : tsupport g⊆interior t.triangle.closedInterior := by
    intro x hx
    by_contra hout
    exact (notMem_tsupport_iff_eventuallyEq.mpr ((t.cellBubbleCompactApprox_local_internal n f x).2 hout)) hx
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈interior t.triangle.closedInterior
    · have h := ((planeNVBCellBubbleCutoff_smooth_internal n).comp t.cellBubble_smooth_internal).mul hf
      exact h.contDiffAt.congr_of_eventuallyEq ((t.cellBubbleCompactApprox_local_internal n f x).1 hx)
    · exact contDiffAt_const.congr_of_eventuallyEq ((t.cellBubbleCompactApprox_local_internal n f x).2 hx)
  exact ⟨⟨g,hg,t.triangle.isCompact_closedInterior.of_isClosed_subset (isClosed_tsupport g) (hs.trans interior_subset),hs.trans hΩ⟩,rfl⟩

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
