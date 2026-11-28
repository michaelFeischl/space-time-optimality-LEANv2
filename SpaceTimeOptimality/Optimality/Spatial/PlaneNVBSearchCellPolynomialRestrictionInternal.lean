module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal

/-! The same scalar polynomial, or its gradient, commutes with physical
restriction to an arbitrary contained triangle. No forest-prefix premise is
needed for these L² identities. -/

public section
open MeasureTheory
namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem searchPolynomialMap_restrict_internal (B C : TwoDimNVBTriangle)
    (h : C.triangle.closedInterior ⊆ B.triangle.closedInterior) (p : ℕ)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) :
    planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume h) ℝ
      (B.searchPolynomialMapInternal p q) = C.searchPolynomialMapInternal p q := by
  apply Lp.ext
  exact (planeNVBSearchCellRestrictLp_ae_internal _ _).trans
    (((B.searchPolynomialMap_ae_internal p q).filter_mono
      (ae_mono (Measure.restrict_mono_set volume h))).trans
      (C.searchPolynomialMap_ae_internal p q).symm)

theorem searchGradientMap_restrict_internal (B C : TwoDimNVBTriangle)
    (h : C.triangle.closedInterior ⊆ B.triangle.closedInterior) (p : ℕ)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) :
    planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume h) NVBPlane
      (B.searchGradientMapInternal p q) = C.searchGradientMapInternal p q := by
  apply Lp.ext
  apply (planeNVBSearchCellRestrictLp_ae_internal _ _).trans
  filter_upwards [(B.searchGradientMap_ae_internal p q).filter_mono
    (ae_mono (Measure.restrict_mono_set volume h)), C.searchGradientMap_ae_internal p q] with y hB hC
  ext i
  exact (hB i).trans (hC i).symm

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
