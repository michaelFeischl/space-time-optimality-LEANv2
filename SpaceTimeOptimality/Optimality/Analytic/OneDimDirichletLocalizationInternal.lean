module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationFEInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationGradientRangeInternal

/-! Exact Dirichlet localization of spatial H¹₀ best approximation
in one physical dimension, on any interval forest. -/

public section

open MeasureTheory Set Polynomial Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- Integrating the cellwise optimal projected derivatives gives one
global conforming finite element. Its squared Sobolev error is exactly
the sum of the local optimal squared errors. -/
theorem OneDimForestMesh.exists_fe_eq_localGradientError_internal {D : SpatialInterval}
    {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q}) (u : SpatialH10 n₁ D.openDomain) :
    ∃ v∈oneDimConformingFESpace D roots p M,‖u-v‖^2=
      ∑ c : M.cells.toFinset,let r := oneDimSearchGradientRestrictionInternal M ⟨c.val,List.mem_toFinset.mp c.property⟩ u
        ‖r-c.val.searchCellProjectorInternal p.val true r‖^2 := by
  obtain ⟨q,hq⟩ := M.dirichletGradientPolynomials_internal p u
  obtain ⟨g,hg⟩ := M.exists_piecewisePolynomialLp_internal (fun c => (q c).val.derivative)
  obtain ⟨z,_,hleft,hright,_,hinc⟩ := D.h10_exists_coordinatePrimitive_internal u
  let du := D.h10CoordinateDerivativeInternal u
  let μ := volume.restrict (Ioo D.left D.right)
  have hi (f : Lp ℝ 2 μ) : Integrable f μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num : (1:ENNReal)≤2))
  have htotal : (∫ t in Ioo D.left D.right,du t)=0 := by
    have h := hinc D.left D.right le_rfl D.left_lt_right.le le_rfl
    rw [hleft,hright,sub_self,intervalIntegral.integral_of_le D.left_lt_right.le,integral_Ioc_eq_integral_Ioo] at h
    exact h.symm
  have hz : (∫ t in Ioo D.left D.right,g t)=0 := by
    rw [← htotal,← M.sum_realCellIntegral_internal g (hi g),← M.sum_realCellIntegral_internal du (hi du)]
    exact Finset.sum_congr rfl fun c _ => (integral_congr_ae (hg c)).trans (hq c).2
  obtain ⟨v,hv⟩ := D.dirichletCoordinateGradient_exists_internal g hz
  have hd : D.h10CoordinateDerivativeInternal v=g := hv
  have hmem := M.mem_fe_of_coordinateGradientPolynomial_internal p v q (fun c => hd ▸ hg c)
  refine ⟨v,hmem,?_⟩
  rw [← M.sum_searchGradientRestriction_sq_internal (u-v)]
  apply Finset.sum_congr rfl
  intro c _
  let S : {a // a∈M.cells} := ⟨c.val,List.mem_toFinset.mp c.property⟩
  let A := oneDimSearchGradientRestrictionInternal M S
  let G : Lp ℝ 2 (volume.restrict (D.openDomain : Set X₁)) := oneDimSearchGlobalGradientInternal v
  obtain ⟨hl,hr⟩ := M.cell_inside c.val S.property
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hl hr)
  have hreal := ((D.coordinatePullback_ae_internal G).symm.filter_mono (ae_mono hμ)).trans (hv ▸ hg c)
  have hphys : ⇑G =ᵐ[volume.restrict c.val.oneDimClosedCell] fun y => (q c).val.derivative.eval (y 0) := by
    apply (c.val.dirichletCell_ae_coordinate_iff_internal _).mpr
    filter_upwards [hreal] with t ht
    simpa [EuclideanSpace.single] using ht
  have hrc : ⇑(A v) =ᵐ[volume.restrict c.val.oneDimClosedCell] ⇑G := oneDimCellL2RestrictionInternal_ae M S G
  have hvp : A v=c.val.searchCellProjectorInternal p.val true (A u) :=
    Lp.ext ((hrc.trans hphys).trans (hq c).1.symm)
  change ‖A (u-v)‖^2=_
  rw [map_sub,hvp]

/-- The manuscript's Dirichlet localization bound in dimension one,
with constant exactly one in the gradient norm. -/
theorem OneDimForestMesh.dirichletLocalization_internal {D : SpatialInterval}
    {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q}) (u : SpatialH10 n₁ D.openDomain) :
    sInf {t : ℝ | ∃ v∈oneDimConformingFESpace D roots p M,t=‖u-v‖^2} ≤
      ∑ c : M.cells.toFinset,let r := oneDimSearchGradientRestrictionInternal M ⟨c.val,List.mem_toFinset.mp c.property⟩ u
        ‖r-c.val.searchCellProjectorInternal p.val true r‖^2 := by
  obtain ⟨v,hv,he⟩ := M.exists_fe_eq_localGradientError_internal p u
  rw [← he]
  apply csInf_le (s:={t : ℝ | ∃ w∈oneDimConformingFESpace D roots p M,t=‖u-w‖^2}) _ (show ‖u-v‖^2∈{t : ℝ | ∃ w∈oneDimConformingFESpace D roots p M,t=‖u-w‖^2} from ⟨v,hv,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨w,_,rfl⟩
  exact sq_nonneg _

end SpaceTimeOptimality.Optimality
