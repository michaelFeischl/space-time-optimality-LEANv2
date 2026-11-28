module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinates
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXSourceEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXSourceCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphTraceZeroLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatDualRieszInnerInternal
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Coordinates of the true parabolic energy in a common Hilbert product.
The same product works for all finite element meshes on the spatial domain. -/

@[expose] public section

open TopologicalSpace Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  (T : {t : ℝ // 0<t})

/-- The compact-test weak graph member with the very same FTC value. -/
noncomputable def heatAmbientAsWeakGraphInternal (x : HeatAmbientXFTCIntersection n Ω T) :
    HeatWeakTimeGraphInternal n Ω T :=
  ⟨x.val.1,⟨x.val.2.val.2,heatFTC_pivot_weak_internal n Ω T x.val.1 x.val.2 x.property⟩⟩

noncomputable def heatAmbientGraphPointInternal (x : HeatAmbientXFTCIntersection n Ω T) :
    HeatAmbientGraphCoordinatesInternal n Ω T :=
  WithLp.toLp 2 (WithLp.toLp 2 (x.val.2.val.2,x.val.1),
    heatWeakTimeGraphTraceZeroLinearInternal n Ω T (heatAmbientAsWeakGraphInternal n Ω T x))

/-- Equality of the source energy and the squared norm of the actual product coordinates. -/
theorem heatAmbientGraphPoint_norm_sq_internal (x : HeatAmbientXFTCIntersection n Ω T) :
    ‖heatAmbientGraphPointInternal n Ω T x‖^2 = heatAmbientXSourceEnergyInternal n Ω T x := by
  rw [heatAmbientXSourceEnergyInternal_eq_gradient_integral,← heatTimeL2V_gradient_norm_sq_integral_internal]
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Same-value subtraction on any three mesh-independent FTC elements is
coordinatewise subtraction, including the chosen derivative and H trace. -/
theorem heatAmbientGraphPoint_sub_internal (x y z : HeatAmbientXFTCIntersection n Ω T)
    (h : z.val.1=x.val.1-y.val.1) :
    heatAmbientGraphPointInternal n Ω T z =
      heatAmbientGraphPointInternal n Ω T x - heatAmbientGraphPointInternal n Ω T y := by
  have hd (a : HeatAmbientXFTCIntersection n Ω T) :=
    heatFTC_pivot_weak_internal n Ω T a.val.1 a.val.2 a.property
  have hdsub : z.val.2.val.2=x.val.2.val.2-y.val.2.val.2 := by
    apply hasHeatWeakTimeDerivativeInternal_unique n Ω T z.val.1 _ _ (hd z)
    rw [h,sub_eq_add_neg,sub_eq_add_neg]
    exact hasHeatWeakTimeDerivativeInternal_add n Ω T (hd x)
      (hasHeatWeakTimeDerivativeInternal_neg n Ω T (hd y))
  have hweak : heatAmbientAsWeakGraphInternal n Ω T z=heatAmbientAsWeakGraphInternal n Ω T x-heatAmbientAsWeakGraphInternal n Ω T y := Subtype.ext h
  have htrace := congrArg (heatWeakTimeGraphTraceZeroLinearInternal n Ω T) hweak
  rw [map_sub] at htrace
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply (WithLp.equiv 2 _).injective
    exact Prod.ext hdsub h
  · exact htrace

/-- The change seen by the Hilbert block theorem has precisely the true
physical three-term source energy. -/
theorem heatAmbientGraphPoint_dist_sq_internal (x y z : HeatAmbientXFTCIntersection n Ω T)
    (h : z.val.1=x.val.1-y.val.1) :
    ‖heatAmbientGraphPointInternal n Ω T x - heatAmbientGraphPointInternal n Ω T y‖^2 =
      heatAmbientXSourceEnergyInternal n Ω T z := by
  rw [← heatAmbientGraphPoint_sub_internal n Ω T x y z h, heatAmbientGraphPoint_norm_sq_internal]

end SpaceTimeOptimality.Optimality
