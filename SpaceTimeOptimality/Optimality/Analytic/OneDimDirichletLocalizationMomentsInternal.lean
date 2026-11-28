module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationCellMeanInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPiecewiseInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalComparisonDensityInternal

/-! The polynomial representing each actual projected gradient and
its exact real-coordinate integral over that leaf. -/

public section

open MeasureTheory Set Polynomial Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- The coordinate integral on the open real interval equals the full
physical Euclidean integral on the closed leaf. -/
theorem SpatialInterval.dirichletCell_integral_coordinate_internal (c : SpatialInterval) (g : X₁→ℝ) :
    (∫ t in Ioo c.left c.right,g (EuclideanSpace.single 0 t)) = ∫ y in c.oneDimClosedCell,g y := by
  have h := c.integral_coordinate_closedCell_eq_interval (fun t => g (EuclideanSpace.single 0 t))
  rw [intervalIntegral.integral_of_le c.left_lt_right.le,integral_Ioc_eq_integral_Ioo] at h
  refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg g ?_))
  ext j
  fin_cases j
  simp

/-- Choose the derivative polynomials witnessing exactly the local
L² projections used by the practical search. On each physical real
interval their integrals equal that of the original Sobolev derivative. -/
theorem OneDimForestMesh.dirichletGradientPolynomials_internal {D : SpatialInterval} {roots : {m : ℕ // 0 < m}}
    [Fact (Bornology.IsBounded (D.openDomain : Set X₁))] (M : OneDimForestMesh D roots)
    (p : {q : ℕ // 1 ≤ q}) (u : SpatialH10 n₁ D.openDomain) :
    ∃ q : M.cells.toFinset → degreeLT ℝ (p.val+1),∀ c : M.cells.toFinset,
      let r := oneDimSearchGradientRestrictionInternal M ⟨c.val,List.mem_toFinset.mp c.property⟩ u
      let d := c.val.searchCellProjectorInternal p.val true r
      (⇑d =ᵐ[volume.restrict c.val.oneDimClosedCell] fun y => (q c).val.derivative.eval (y 0)) ∧
      (∫ t in Ioo c.val.left c.val.right,(q c).val.derivative.eval t)=
        ∫ t in Ioo c.val.left c.val.right,D.coordinatePullbackInternal (oneDimSearchGlobalGradientInternal u) t := by
  let s (c : M.cells.toFinset) := (⟨c.val,List.mem_toFinset.mp c.property⟩ : {a // a∈M.cells})
  let r (c : M.cells.toFinset) := oneDimSearchGradientRestrictionInternal M (s c) u
  let d (c : M.cells.toFinset) := c.val.searchCellProjectorInternal p.val true (r c)
  have h (c : M.cells.toFinset) := (c.val.searchCellProjectorInternal_spec p.val true (r c)).1
  let q (c : M.cells.toFinset) := (h c).choose
  have hq (c : M.cells.toFinset) : ⇑(d c) =ᵐ[volume.restrict c.val.oneDimClosedCell] fun y => (q c).val.derivative.eval (y 0) := by
    have he : c.val.searchCellPolynomialMapInternal p.val true (q c)=d c := (h c).choose_spec
    rw [← he]
    simpa only [Polynomial.deriv] using c.val.searchCellPolynomialMapInternal_gradient_ae p.val (q c)
  refine ⟨q,fun c => ⟨hq c,?_⟩⟩
  let G : Lp ℝ 2 (volume.restrict (D.openDomain : Set X₁)) := oneDimSearchGlobalGradientInternal u
  have hr : ⇑(r c) =ᵐ[volume.restrict c.val.oneDimClosedCell] G :=
    oneDimCellL2RestrictionInternal_ae M (s c) G
  obtain ⟨hl,hu⟩ := M.cell_inside c.val (List.mem_toFinset.mp c.property)
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hl hu)
  have hreal := (D.coordinatePullback_ae_internal G).filter_mono (ae_mono hμ)
  calc
    _ = ∫ y in c.val.oneDimClosedCell,(q c).val.derivative.eval (y 0) := by
      simpa [EuclideanSpace.single] using c.val.dirichletCell_integral_coordinate_internal (fun y => (q c).val.derivative.eval (y 0))
    _ = ∫ y in c.val.oneDimClosedCell,d c y := integral_congr_ae (hq c).symm
    _ = ∫ y in c.val.oneDimClosedCell,r c y := c.val.searchGradientProjector_integral_internal p (r c)
    _ = ∫ y in c.val.oneDimClosedCell,G y := integral_congr_ae hr
    _ = ∫ t in Ioo c.val.left c.val.right,G (EuclideanSpace.single 0 t) := (c.val.dirichletCell_integral_coordinate_internal G).symm
    _ = _ := integral_congr_ae hreal.symm

end SpaceTimeOptimality.Optimality
