module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalAreaInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
import Mathlib.Analysis.Convex.Topology

/-! The physical estimator size |K|¹ᐟ² and metric diameter on every
descendant of the fixed, compatibly labeled planar initial triangulation. -/

public section

open Set Metric MeasureTheory EuclideanGeometry

namespace SpaceTimeOptimality.Optimality

theorem TwoDimNVBTriangle.area_le_diam_sq_internal (t : TwoDimNVBTriangle) :
    volume.real t.triangle.closedInterior≤diam t.triangle.closedInterior^2/2 := by
  rw [t.area_eq_volume_internal,t.triangle.volume_eq_mul_sin (by decide : (0:Fin 3)≠1)
    (by decide : (0:Fin 3)≠2) (by decide : (1:Fin 3)≠2)]
  let d := diam t.triangle.closedInterior
  let v := t.triangle.points
  have vert (i : Fin 3) : v i∈t.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact subset_convexHull ℝ _ (mem_range_self i)
  have le (i j : Fin 3) : dist (v i) (v j)≤d :=
    dist_le_diam_of_mem t.triangle.isCompact_closedInterior.isBounded (vert i) (vert j)
  have hprod := mul_le_mul (le 0 1) (le 1 2) dist_nonneg diam_nonneg
  have hsin := Real.sin_le_one (angle (v 0) (v 1) (v 2))
  have h := mul_le_mul_of_nonneg_left hsin (mul_nonneg (dist_nonneg (x:=v 0) (y:=v 1)) (dist_nonneg (x:=v 1) (y:=v 2)))
  change 2⁻¹*dist (v 0) (v 1)*dist (v 1) (v 2)*Real.sin (angle (v 0) (v 1) (v 2))≤d^2/2
  linarith only [h,hprod]

/-- All conforming meshes in the planar forest share one squared diameter
to area comparison constant, depending only on the tagged initial triangles. -/
theorem PlaneNVBInitialV2.exists_uniform_diam_area_internal {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) :
    ∃ C : ℝ,1≤C ∧ ∀ z : PlaneNVBNode r,
      let K := (a.nodeTriangle z).triangle.closedInterior
      volume.real K≤diam K^2/2 ∧ diam K^2≤C*volume.real K := by
  let ratio := fun i => 4*(a.val i).legEnergyInternal / volume.real (a.val i).triangle.closedInterior
  have pos i : 0≤ratio i := div_nonneg (mul_nonneg (by norm_num) (a.val i).legEnergy_nonneg_internal) (a.val i).area_pos_internal.le
  refine ⟨1+∑ i,ratio i,by linarith only [Finset.sum_nonneg (s:=Finset.univ) fun i _ => pos i],?_⟩
  intro z K
  refine ⟨(a.nodeTriangle z).area_le_diam_sq_internal,(a.nodeTriangle z).legEnergy_diam_bounds_internal.2.trans ?_⟩
  have hr : ratio z.root≤∑ i,ratio i := Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ _)
  have hroot : 4*(a.val z.root).legEnergyInternal≤(1+∑ i,ratio i)*volume.real (a.val z.root).triangle.closedInterior := by
    apply (div_le_iff₀ (a.val z.root).area_pos_internal).mp
    exact hr.trans (le_add_of_nonneg_left zero_le_one)
  change 4*((a.val z.root).descendant z.path).legEnergyInternal≤
    (1+∑ i,ratio i)*volume.real ((a.val z.root).descendant z.path).triangle.closedInterior
  rw [TwoDimNVBTriangle.legEnergy_descendant_internal,TwoDimNVBTriangle.area_descendant_internal,
    ← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hroot (by positivity)

end SpaceTimeOptimality.Optimality
