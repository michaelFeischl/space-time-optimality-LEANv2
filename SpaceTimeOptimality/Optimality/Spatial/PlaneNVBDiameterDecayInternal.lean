module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangleV2
public import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.Convex

/-! A physical size for a labelled planar NVB triangle halves exactly on
each split. It is equivalent to its squared metric diameter. -/

@[expose] public section

open Set Metric

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

/-- The sum of the squared lengths of the two edges at the newest vertex. -/
noncomputable def legEnergyInternal (t : TwoDimNVBTriangle) : ℝ :=
  dist (t.triangle.points 1) (t.triangle.points 0)^2 + dist (t.triangle.points 1) (t.triangle.points 2)^2

theorem legEnergy_nonneg_internal (t : TwoDimNVBTriangle) : 0≤t.legEnergyInternal :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem legEnergy_selectedChild_internal (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).legEnergyInternal=t.legEnergyInternal/2 := by
  let a := t.triangle.points 0
  let b := t.triangle.points 1
  let c := t.triangle.points 2
  have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq b a c
  have hm : midpoint ℝ a c=t.edgeMidpoint := rfl
  rw [hm,dist_comm b t.edgeMidpoint] at h
  have ha : dist t.edgeMidpoint a=dist a c/2 := by
    rw [← hm,dist_midpoint_left,Real.norm_two]; ring
  have hc : dist t.edgeMidpoint c=dist a c/2 := by
    rw [← hm,dist_midpoint_right,Real.norm_two]; ring
  cases side
  · change dist t.edgeMidpoint a^2+dist t.edgeMidpoint b^2=(dist b a^2+dist b c^2)/2
    rw [ha]; linarith only [h]
  · change dist t.edgeMidpoint c^2+dist t.edgeMidpoint b^2=(dist b a^2+dist b c^2)/2
    rw [hc]; linarith only [h]

theorem legEnergy_descendant_internal (t : TwoDimNVBTriangle) (p : List Bool) :
    (t.descendant p).legEnergyInternal=t.legEnergyInternal/(2:ℝ)^p.length := by
  induction p generalizing t with
  | nil => simp [descendant]
  | cons b q ih =>
    change ((t.selectedChild b).descendant q).legEnergyInternal=_
    rw [ih,legEnergy_selectedChild_internal,List.length_cons,pow_succ]
    ring

/-- Uniform two-sided geometric control in absolute physical coordinates.
The two constants are independent of the initial triangle shape. -/
theorem legEnergy_diam_bounds_internal (t : TwoDimNVBTriangle) :
    t.legEnergyInternal≤2*diam t.triangle.closedInterior^2 ∧
      diam t.triangle.closedInterior^2≤4*t.legEnergyInternal := by
  let v := t.triangle.points
  let d := diam t.triangle.closedInterior
  let e := t.legEnergyInternal
  have vert (i : Fin 3) : v i∈t.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact subset_convexHull ℝ _ (mem_range_self i)
  have le (i j : Fin 3) : dist (v i) (v j)≤d :=
    dist_le_diam_of_mem t.triangle.isCompact_closedInterior.isBounded (vert i) (vert j)
  have ec : e=dist (v 1) (v 0)^2+dist (v 1) (v 2)^2 := rfl
  constructor
  · change e≤2*d^2
    rw [ec]
    linarith only [pow_le_pow_left₀ dist_nonneg (le 1 0) 2,pow_le_pow_left₀ dist_nonneg (le 1 2) 2]
  · have hsq : (Real.sqrt e)^2=e := Real.sq_sqrt t.legEnergy_nonneg_internal
    have bound (i : Fin 3) : dist (v 1) (v i)≤Real.sqrt e := by
      apply (Real.le_sqrt dist_nonneg t.legEnergy_nonneg_internal).mpr
      change dist (v 1) (v i)^2≤e
      rw [ec]
      fin_cases i <;> simp <;> positivity
    have hD : d≤2*Real.sqrt e := by
      change diam t.triangle.closedInterior≤_
      rw [← Affine.Simplex.convexHull_eq_closedInterior,convexHull_diam]
      apply diam_le_of_forall_dist_le (by positivity)
      rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩
      have triangle := dist_triangle (v i) (v 1) (v j)
      rw [dist_comm (v i) (v 1)] at triangle
      linarith only [triangle,bound i,bound j]
    change d^2≤4*e
    nlinarith only [pow_le_pow_left₀ (diam_nonneg (s:=t.triangle.closedInterior)) hD 2,hsq]

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
