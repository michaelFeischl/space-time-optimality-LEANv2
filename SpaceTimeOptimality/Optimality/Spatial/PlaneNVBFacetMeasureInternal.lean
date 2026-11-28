module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Combination

/-! Surface measure of an actual one-dimensional face of an NVB triangle.
The reference parameter runs from zero to one and carries its physical
length Jacobian. -/

@[expose] public section

open Set MeasureTheory Affine
open scoped ENNReal

namespace SpaceTimeOptimality.Optimality

/-- Arclength on the physical closed segment in the planar mesh. -/
noncomputable def planeNVBEdgeMeasureInternal (x y : NVBPlane) : Measure NVBPlane :=
  (μH[1]).restrict (segment ℝ x y)

theorem planeNVBEdgeMeasure_swap_internal (x y : NVBPlane) :
    planeNVBEdgeMeasureInternal y x=planeNVBEdgeMeasureInternal x y := by
  unfold planeNVBEdgeMeasureInternal
  rw [segment_symm]

theorem planeNVBEdgeMeasure_univ_internal (x y : NVBPlane) :
    planeNVBEdgeMeasureInternal x y univ=edist x y := by
  simp [planeNVBEdgeMeasureInternal]

/-- The affine reference parameter pushes forward its length-weighted
Lebesgue measure to the actual restricted one-dimensional Hausdorff measure. -/
theorem planeNVBEdgeMeasure_map_internal (x y : NVBPlane) :
    planeNVBEdgeMeasureInternal x y =
      nndist x y • Measure.map (AffineMap.lineMap (k:=ℝ) x y) (volume.restrict (Icc (0:ℝ) 1)) := by
  ext s hs
  rw [planeNVBEdgeMeasureInternal,Measure.restrict_apply hs,segment_eq_image_lineMap,← image_preimage_inter,
    hausdorffMeasure_lineMap_image,hausdorffMeasure_real,Measure.smul_apply,
    Measure.map_apply AffineMap.lineMap_continuous.measurable hs,Measure.restrict_apply (AffineMap.lineMap_continuous.measurable hs)]

/-- Integration against a physical edge equals integration on the unit
interval times the physical endpoint distance. -/
theorem planeNVBEdgeMeasure_integral_internal (x y : NVBPlane) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : NVBPlane→E) (hf : StronglyMeasurable f) :
    (∫ z,f z ∂planeNVBEdgeMeasureInternal x y) =
      dist x y • ∫ t in Icc (0:ℝ) 1,f (AffineMap.lineMap x y t) := by
  rw [planeNVBEdgeMeasure_map_internal,integral_smul_nnreal_measure,integral_map AffineMap.lineMap_continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

namespace TwoDimNVBTriangle

/-- On any of the three faces the physical point set is exactly the
segment joining the two vertices of that opposite face. -/
theorem facet_closedInterior_eq_segment_internal (t : TwoDimNVBTriangle) (i : Fin 3) :
    let F := t.triangle.faceOpposite i
    F.closedInterior=segment ℝ (F.points 0) (F.points 1) := by
  intro F
  have h : range F.points={F.points 0,F.points 1} := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · rintro (h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(mem_singleton_iff.mp h).symm⟩
  rw [← Simplex.convexHull_eq_closedInterior,h,convexHull_pair]

/-- Surface measure and its strictly positive finite mass on the actual
face sub-simplex, independent of the NVB tag or vertex numbering. -/
theorem facet_measure_internal (t : TwoDimNVBTriangle) (i : Fin 3) :
    let F := t.triangle.faceOpposite i
    let μ : Measure NVBPlane := (μH[1]).restrict F.closedInterior
    μ=planeNVBEdgeMeasureInternal (F.points 0) (F.points 1) ∧
      μ univ=edist (F.points 0) (F.points 1) ∧ 0<μ univ ∧ μ univ<⊤ := by
  intro F μ
  have he : μ=planeNVBEdgeMeasureInternal (F.points 0) (F.points 1) :=
    congrArg (Measure.restrict (μH[1])) (t.facet_closedInterior_eq_segment_internal i)
  have hne : F.points 0≠F.points 1 := F.independent.injective.ne (by decide)
  rw [he,planeNVBEdgeMeasure_univ_internal]
  exact ⟨rfl,rfl,edist_pos.mpr hne,edist_lt_top ..⟩

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
