module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellSplitEnergyInternal

/-! Bisection can only decrease the sum of the child squared best spatial
approximation errors, for the genuine value or gradient polynomial spaces. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

private theorem projected_child_error {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    (V : (B : TwoDimNVBTriangle) → Q →ₗ[ℝ] Lp E 2 (volume.restrict B.triangle.closedInterior))
    (B : TwoDimNVBTriangle)
    (hV : ∀ d q,planeNVBSearchCellRestrictLpInternal (B.searchCell_child_measure_subset_internal d) E (V B q)=V (B.selectedChild d) q)
    (g : Lp E 2 (volume.restrict B.triangle.closedInterior)) :
    let R := fun d => planeNVBSearchCellRestrictLpInternal (B.searchCell_child_measure_subset_internal d) E
    let err := fun d => ‖R d g-(V (B.selectedChild d)).range.starProjection (R d g)‖^2
    err false+err true≤‖g-(V B).range.starProjection g‖^2 := by
  intro R err
  obtain ⟨q,hq⟩ := (Submodule.starProjection_apply_mem (V B).range g)
  have le (d : Bool) : err d≤‖R d (g-(V B).range.starProjection g)‖^2 := by
    let S := (V (B.selectedChild d)).range
    let z : S := ⟨V (B.selectedChild d) q,⟨q,rfl⟩⟩
    have hb : BddBelow (Set.range fun v : S => ‖R d g-v.val‖) := ⟨0,by
      rintro _ ⟨v,rfl⟩
      exact norm_nonneg _⟩
    have hmin := (Submodule.starProjection_minimal (U:=S) (R d g)).le.trans (ciInf_le hb z)
    rw [map_sub,← hq,show R d (V B q)=_ from hV d q]
    exact pow_le_pow_left₀ (norm_nonneg _) hmin 2
  exact (add_le_add (le false) (le true)).trans_eq (B.searchCell_restricted_energy_internal _)

theorem searchCell_child_value_error_internal (B : TwoDimNVBTriangle) (p : ℕ)
    (g : Lp ℝ 2 (volume.restrict B.triangle.closedInterior)) :
    let R := fun d => planeNVBSearchCellRestrictLpInternal (B.searchCell_child_measure_subset_internal d) ℝ
    let err := fun d => ‖R d g-(B.selectedChild d).searchValueProjectorInternal p (R d g)‖^2
    err false+err true≤‖g-B.searchValueProjectorInternal p g‖^2 := by
  apply projected_child_error (fun C => C.searchPolynomialMapInternal p) B _ g
  intro d q
  apply Lp.ext
  exact (planeNVBSearchCellRestrictLp_ae_internal _ _).trans
    (((B.searchPolynomialMap_ae_internal p q).filter_mono (ae_mono (B.searchCell_child_measure_subset_internal d))).trans
    ((B.selectedChild d).searchPolynomialMap_ae_internal p q).symm)

theorem searchCell_child_gradient_error_internal (B : TwoDimNVBTriangle) (p : ℕ)
    (g : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior)) :
    let R := fun d => planeNVBSearchCellRestrictLpInternal (B.searchCell_child_measure_subset_internal d) NVBPlane
    let err := fun d => ‖R d g-(B.selectedChild d).searchGradientProjectorInternal p (R d g)‖^2
    err false+err true≤‖g-B.searchGradientProjectorInternal p g‖^2 := by
  apply projected_child_error (fun C => C.searchGradientMapInternal p) B _ g
  intro d q
  apply Lp.ext
  apply (planeNVBSearchCellRestrictLp_ae_internal _ _).trans
  filter_upwards [((B.searchGradientMap_ae_internal p q).filter_mono (ae_mono (B.searchCell_child_measure_subset_internal d))),
    (B.selectedChild d).searchGradientMap_ae_internal p q] with y hp hc
  ext i
  exact (hp i).trans (hc i).symm

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
