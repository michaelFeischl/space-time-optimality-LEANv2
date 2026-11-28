module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinatesInternal

/-! Linear graph coordinates on the compact-test definition of the true
parabolic space. These allow mesh trial subspaces to be mapped into the
common Hilbert product without assigning a different norm to a weak value. -/

@[expose] public section

open TopologicalSpace Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  (T : {t : ℝ // 0<t})

/-- The selected distributional time derivative is linear on its true domain. -/
noncomputable def heatWeakGraphDerivativeLinearInternal :
    HeatWeakTimeGraphInternal n Ω T →ₗ[ℝ] HeatTimeL2VDual n Ω T where
  toFun := heatWeakTimeGraphDerivativeInternal n Ω T
  map_add' x y := by
    have hx := (heatWeakTimeGraphInternal_hasDerivative_iff n Ω T x _).2 rfl
    have hy := (heatWeakTimeGraphInternal_hasDerivative_iff n Ω T y _).2 rfl
    exact ((heatWeakTimeGraphInternal_hasDerivative_iff n Ω T (x+y) _).mp
      (hasHeatWeakTimeDerivativeInternal_add n Ω T hx hy)).symm
  map_smul' r x := by
    have hx := (heatWeakTimeGraphInternal_hasDerivative_iff n Ω T x _).2 rfl
    exact ((heatWeakTimeGraphInternal_hasDerivative_iff n Ω T (r•x) _).mp
      (hasHeatWeakTimeDerivativeInternal_smul n Ω T r hx)).symm

/-- The source graph embedded linearly by its derivative, value, and H trace. -/
noncomputable def heatWeakGraphCoordinateLinearInternal :
    HeatWeakTimeGraphInternal n Ω T →ₗ[ℝ] HeatAmbientGraphCoordinatesInternal n Ω T where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (heatWeakGraphDerivativeLinearInternal n Ω T x,x.val),
    heatWeakTimeGraphTraceZeroLinearInternal n Ω T x)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · apply (WithLp.equiv 2 _).injective
      exact Prod.ext (map_add (heatWeakGraphDerivativeLinearInternal n Ω T) x y) rfl
    · exact map_add (heatWeakTimeGraphTraceZeroLinearInternal n Ω T) x y
  map_smul' r x := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · apply (WithLp.equiv 2 _).injective
      exact Prod.ext (map_smul (heatWeakGraphDerivativeLinearInternal n Ω T) r x) rfl
    · exact map_smul (heatWeakTimeGraphTraceZeroLinearInternal n Ω T) r x

theorem heatWeakGraphCoordinateLinear_injective_internal :
    Function.Injective (heatWeakGraphCoordinateLinearInternal n Ω T) := by
  intro x y h
  exact Subtype.ext (congrArg (fun w : HeatAmbientGraphCoordinatesInternal n Ω T => w.fst.snd) h)

/-- Weak graph and time-FTC coordinates of the same field coincide in all
three components. -/
theorem heatWeakGraphCoordinateLinear_asWeak_internal (x : HeatAmbientXFTCIntersection n Ω T) :
    heatWeakGraphCoordinateLinearInternal n Ω T (heatAmbientAsWeakGraphInternal n Ω T x) =
      heatAmbientGraphPointInternal n Ω T x := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply (WithLp.equiv 2 _).injective
    have hd : heatWeakTimeGraphDerivativeInternal n Ω T
        (heatAmbientAsWeakGraphInternal n Ω T x) = x.val.2.val.2 :=
      ((heatWeakTimeGraphInternal_hasDerivative_iff n Ω T
        (heatAmbientAsWeakGraphInternal n Ω T x) x.val.2.val.2).mp
        (heatFTC_pivot_weak_internal n Ω T x.val.1 x.val.2 x.property)).symm
    exact Prod.ext hd rfl
  · rfl

end SpaceTimeOptimality.Optimality
