module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientValue
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellPolynomialMap
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientMemLpInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientMap
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellValueProjectorCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientProjectorCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialVolumeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialLaplacianBridgeInternal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Spatial search projectors onto actual bivariate polynomial values and
gradients of one scalar polynomial, evaluated on the physical triangle. -/

@[expose] public section

open MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

variable (B : TwoDimNVBTriangle) (p : ℕ)

theorem searchPolynomialMap_ae_internal (q : restrictTotalDegree (Fin 2) ℝ p) :
    ⇑(B.searchPolynomialMapInternal p q)=ᵐ[volume.restrict B.triangle.closedInterior]
      fun x => MvPolynomial.eval (fun z => x z) q.val :=
  heatSimplexPolynomialEvalLp_ae_internal 2 B.triangle q.val

theorem searchGradientMap_ae_internal (q : restrictTotalDegree (Fin 2) ℝ p) :
    ∀ᵐ x ∂volume.restrict B.triangle.closedInterior,∀ i : Fin 2,
      B.searchGradientMapInternal p q x i =
        deriv (fun s : ℝ => MvPolynomial.eval (fun j => x j+s*(EuclideanSpace.single i (1:ℝ) : NVBPlane) j) q.val) 0 := by
  filter_upwards [(searchCellGradientValue_memLp_internal B q.val).coeFn_toLp] with x hx
  intro i
  change ((searchCellGradientValue_memLp_internal B q.val).toLp _ x) i=_
  rw [hx,planeNVBNormalPolynomial_deriv_internal]
  change MvPolynomial.eval _ (pderiv i q.val)=_
  simp [planeNVBNormalPolynomialInternal,EuclideanSpace.single]

theorem searchValueProjector_spec_internal (f : Lp ℝ 2 (volume.restrict B.triangle.closedInterior)) :
    B.searchValueProjectorInternal p f∈(B.searchPolynomialMapInternal p).range ∧
      f-B.searchValueProjectorInternal p f∈(B.searchPolynomialMapInternal p).rangeᗮ :=
  (searchValueProjector_eq_iff B p f (B.searchValueProjectorInternal p f)).mp rfl

theorem searchGradientProjector_spec_internal (g : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior)) :
    B.searchGradientProjectorInternal p g∈(B.searchGradientMapInternal p).range ∧
      g-B.searchGradientProjectorInternal p g∈(B.searchGradientMapInternal p).rangeᗮ :=
  (searchGradientProjector_eq_iff B p g (B.searchGradientProjectorInternal p g)).mp rfl

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
