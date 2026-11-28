module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBDiameterDecayInternal
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.Convex.Between

/-! Exact decrease of the physical Lebesgue area used in the planar
cell estimator and the Binev search price. -/

public section

open MeasureTheory EuclideanGeometry

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

/-- Lebesgue area of the closed physical cell equals its Euclidean
simplex area, which is strictly positive by affine independence. -/
theorem area_eq_volume_internal (t : TwoDimNVBTriangle) :
    volume.real t.triangle.closedInterior=t.triangle.volume :=
  (t.triangle.volume_eq_volume_real_closedInterior (by simp [NVBPlane])).symm

theorem area_pos_internal (t : TwoDimNVBTriangle) : 0<volume.real t.triangle.closedInterior :=
  t.area_eq_volume_internal.symm ▸ t.triangle.volume_pos

theorem area_selectedChild_internal (t : TwoDimNVBTriangle) (side : Bool) :
    volume.real (t.selectedChild side).triangle.closedInterior=volume.real t.triangle.closedInterior/2 := by
  rw [area_eq_volume_internal,area_eq_volume_internal]
  let a := t.triangle.points 0
  let b := t.triangle.points 1
  let c := t.triangle.points 2
  let m := t.edgeMidpoint
  have hne : a≠c := t.triangle.independent.injective.ne (by decide : (0 : Fin 3)≠2)
  have hs : Sbtw ℝ a m c := sbtw_midpoint_of_ne ℝ hne
  have formula (s : TwoDimNVBTriangle) : s.triangle.volume=
      2⁻¹*dist (s.triangle.points 2) (s.triangle.points 0)*dist (s.triangle.points 0) (s.triangle.points 1)*
        Real.sin (angle (s.triangle.points 2) (s.triangle.points 0) (s.triangle.points 1)) :=
    s.triangle.volume_eq_mul_sin (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1) (by decide : (0:Fin 3)≠1)
  rw [formula]
  cases side
  · change 2⁻¹*dist b a*dist a m*Real.sin (angle b a m)=_
    have hp := t.triangle.volume_eq_mul_sin (by decide : (1:Fin 3)≠0) (by decide : (1:Fin 3)≠2) (by decide : (0:Fin 3)≠2)
    have hd : dist a m=dist a c/2 := by change dist a (midpoint ℝ a c)=_; rw [dist_left_midpoint,Real.norm_two]; ring
    rw [hd,hs.angle_eq_right b,hp]
    change _=2⁻¹*dist b a*dist a c*Real.sin (angle b a c)/2
    ring
  · change 2⁻¹*dist b c*dist c m*Real.sin (angle b c m)=_
    have hp := t.triangle.volume_eq_mul_sin (by decide : (1:Fin 3)≠2) (by decide : (1:Fin 3)≠0) (by decide : (2:Fin 3)≠0)
    have hd : dist c m=dist c a/2 := by
      change dist c (midpoint ℝ a c)=_; rw [dist_right_midpoint,Real.norm_two,dist_comm a c]; ring
    rw [hd,hs.symm.angle_eq_right b,hp]
    change _=2⁻¹*dist b c*dist c a*Real.sin (angle b c a)/2
    ring

theorem area_descendant_internal (t : TwoDimNVBTriangle) (path : List Bool) :
    volume.real (t.descendant path).triangle.closedInterior=volume.real t.triangle.closedInterior/(2:ℝ)^path.length := by
  induction path generalizing t with
  | nil => simp [descendant]
  | cons b q ih =>
    change volume.real ((t.selectedChild b).descendant q).triangle.closedInterior=_
    rw [ih,area_selectedChild_internal,List.length_cons,pow_succ]
    ring

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
