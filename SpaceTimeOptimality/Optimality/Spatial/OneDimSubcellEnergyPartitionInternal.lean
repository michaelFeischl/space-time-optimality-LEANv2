module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERefinedCellPolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERepresentativeAE
public import SpaceTimeOptimality.Optimality.Analytic.HeatSameEndpointSpaceRestrictionInternal
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The physical descendants of a one-dimensional leaf partition its spatial L² energy. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
  {P U : OneDimForestMesh domain roots}

private noncomputable instance : DecidableEq SpatialInterval := Classical.decEq _

/-- The actual fine leaves lying inside a coarse physical leaf. -/
noncomputable def oneDimCellDescendantsInternal
    (U : OneDimForestMesh domain roots) (T : SpatialInterval) : Finset SpatialInterval :=
  by classical exact U.cells.toFinset.filter (fun J => J.oneDimClosedCell ⊆ T.oneDimClosedCell)

theorem mem_oneDimCellDescendantsInternal (U : OneDimForestMesh domain roots)
    (T J : SpatialInterval) :
    J ∈ oneDimCellDescendantsInternal U T ↔
      J ∈ U.cells ∧ J.oneDimClosedCell ⊆ T.oneDimClosedCell := by
  classical
  unfold oneDimCellDescendantsInternal
  simp only [Finset.mem_filter, List.mem_toFinset]

theorem oneDimCellDescendants_subset_internal (U : OneDimForestMesh domain roots)
    (T J : SpatialInterval) (hJ : J ∈ oneDimCellDescendantsInternal U T) :
    J.oneDimClosedCell ⊆ T.oneDimClosedCell := by
  classical
  unfold oneDimCellDescendantsInternal at hJ
  exact (Finset.mem_filter.mp hJ).2

private theorem endpoint_union_volume_zero (U : OneDimForestMesh domain roots) :
    volume (⋃ J ∈ U.cells.toFinset,
      ({x : EuclideanSpace ℝ (Fin 1) | x 0 = J.left} ∪
        {x : EuclideanSpace ℝ (Fin 1) | x 0 = J.right})) = 0 := by
  classical
  apply (measure_biUnion_null_iff U.cells.toFinset.countable_toSet).2
  intro J hJ
  exact measure_union_null (oneDimFE_endpoint_volume_zero J.left)
    (oneDimFE_endpoint_volume_zero J.right)

/-- Up to null endpoints, the open fine descendants exactly fill the closed
coarse cell; no assumed partition identity is used. -/
theorem oneDimCellDescendants_open_ae_eq_internal
    (href : P.Refines U) (T : {v : SpatialInterval // v ∈ P.cells}) :
    (⋃ J ∈ oneDimCellDescendantsInternal U T.val,
      {x : EuclideanSpace ℝ (Fin 1) | J.left < x 0 ∧ x 0 < J.right})
      =ᵐ[volume] T.val.oneDimClosedCell := by
  classical
  let D := oneDimCellDescendantsInternal U T.val
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    ⋃ J ∈ D, {x | J.left < x 0 ∧ x 0 < J.right}
  change S =ᵐ[volume] T.val.oneDimClosedCell
  rw [ae_eq_set]
  constructor
  · have hsub : S ⊆ T.val.oneDimClosedCell := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨J,hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hJD,hx⟩
      have hJT : J.oneDimClosedCell ⊆ T.val.oneDimClosedCell :=
        (Finset.mem_filter.mp (show J ∈ U.cells.toFinset.filter
          (fun K => K.oneDimClosedCell ⊆ T.val.oneDimClosedCell) from hJD)).2
      exact hJT ⟨hx.1.le,hx.2.le⟩
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  · have hsub : T.val.oneDimClosedCell \ S ⊆
        ({x : EuclideanSpace ℝ (Fin 1) | x 0 = T.val.left} ∪
          {x | x 0 = T.val.right}) ∪
        (⋃ J ∈ U.cells.toFinset,
          ({x | x 0 = J.left} ∪ {x | x 0 = J.right})) := by
      intro x hx
      have hxT : x ∈ T.val.oneDimClosedCell := hx.1
      have hxnot : x ∉ S := hx.2
      by_cases hleft : x 0 = T.val.left
      · exact Or.inl (Or.inl hleft)
      by_cases hright : x 0 = T.val.right
      · exact Or.inl (Or.inr hright)
      right
      have hxTi : x 0 ∈ Ioo T.val.left T.val.right := by
        change T.val.left ≤ x 0 ∧ x 0 ≤ T.val.right at hxT
        exact ⟨lt_of_le_of_ne hxT.1 (Ne.symm hleft), lt_of_le_of_ne hxT.2 hright⟩
      have hxDom : x 0 ∈ Icc domain.left domain.right := by
        have hinside := P.cell_inside T.val T.property
        exact ⟨hinside.1.trans hxTi.1.le, hxTi.2.le.trans hinside.2⟩
      obtain ⟨J,hJU,hxJ⟩ := (U.cells_cover_iff (x 0)).mp hxDom
      have hJFin : J ∈ U.cells.toFinset := List.mem_toFinset.mpr hJU
      by_cases hJL : x 0 = J.left
      · exact Set.mem_iUnion.mpr ⟨J,Set.mem_iUnion.mpr ⟨hJFin,Or.inl hJL⟩⟩
      by_cases hJR : x 0 = J.right
      · exact Set.mem_iUnion.mpr ⟨J,Set.mem_iUnion.mpr ⟨hJFin,Or.inr hJR⟩⟩
      have hxJi : x 0 ∈ Ioo J.left J.right :=
        ⟨lt_of_le_of_ne hxJ.1 (Ne.symm hJL),lt_of_le_of_ne hxJ.2 hJR⟩
      have hJT : J.oneDimClosedCell ⊆ T.val.oneDimClosedCell :=
        OneDimForestMesh.subset_of_refines_overlap_internal href
          ⟨J,hJU⟩ T hxJi hxTi
      have hJD : J ∈ D := by
        change J ∈ U.cells.toFinset.filter
          (fun K => K.oneDimClosedCell ⊆ T.val.oneDimClosedCell)
        exact Finset.mem_filter.mpr ⟨hJFin,hJT⟩
      exact False.elim (hxnot (Set.mem_iUnion.mpr ⟨J,
        Set.mem_iUnion.mpr ⟨hJD,hxJi⟩⟩))
    exact measure_mono_null hsub
      (measure_union_null
        (measure_union_null (oneDimFE_endpoint_volume_zero T.val.left)
          (oneDimFE_endpoint_volume_zero T.val.right))
        (endpoint_union_volume_zero U))

private theorem cellLp_norm_sq_integral (T : SpatialInterval)
    (g : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) :
    ‖g‖ ^ 2 = ∫ x in T.oneDimClosedCell, (g x) ^ 2 ∂volume := by
  rw [← real_inner_self_eq_norm_sq g, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Squared physical `L²` energy of a coarse cell is exactly the sum of the
energies of its actual leaves in a finer mesh. -/
theorem oneDimSubcellL2_energy_partition_internal
    (href : P.Refines U) (T : {v : SpatialInterval // v ∈ P.cells})
    (g : Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)) :
    ‖g‖ ^ 2 =
      ∑ J : {J : SpatialInterval // J ∈ oneDimCellDescendantsInternal U T.val},
        ‖oneDimSubcellL2RestrictionInternal T.val J.val
          (oneDimCellDescendants_subset_internal U T.val J.val J.property) g‖ ^ 2 := by
  classical
  let D := oneDimCellDescendantsInternal U T.val
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (g x) ^ 2
  let O : SpatialInterval → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun J => {x | J.left < x 0 ∧ x 0 < J.right}
  have hInt : IntegrableOn f T.val.oneDimClosedCell volume := by
    change Integrable f (volume.restrict T.val.oneDimClosedCell)
    simpa only [f, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using
      (L2.integrable_inner (𝕜 := ℝ) g g)
  have hOpen : ∀ J ∈ D, MeasurableSet (O J) := by
    intro J hJ
    change MeasurableSet {x : EuclideanSpace ℝ (Fin 1) |
      J.left < x 0 ∧ x 0 < J.right}
    rw [oneDimFE_openCell_eq_interior]
    exact isOpen_interior.measurableSet
  have hDisj : Set.Pairwise (↑D) (fun J K => Disjoint (O J) (O K)) := by
    intro J hJD K hKD hne
    apply Set.disjoint_left.mpr
    intro x hxJ hxK
    have hJU : J ∈ U.cells :=
      List.mem_toFinset.mp (Finset.mem_filter.mp (show J ∈ U.cells.toFinset.filter
        (fun A => A.oneDimClosedCell ⊆ T.val.oneDimClosedCell) from hJD)).1
    have hKU : K ∈ U.cells :=
      List.mem_toFinset.mp (Finset.mem_filter.mp (show K ∈ U.cells.toFinset.filter
        (fun A => A.oneDimClosedCell ⊆ T.val.oneDimClosedCell) from hKD)).1
    exact U.cells_interior_disjoint J K hJU hKU hne (x 0) hxJ hxK
  have hSub : ∀ J ∈ D, O J ⊆ T.val.oneDimClosedCell := by
    intro J hJD x hx
    have hJT : J.oneDimClosedCell ⊆ T.val.oneDimClosedCell :=
      (Finset.mem_filter.mp (show J ∈ U.cells.toFinset.filter
        (fun A => A.oneDimClosedCell ⊆ T.val.oneDimClosedCell) from hJD)).2
    exact hJT ⟨hx.1.le,hx.2.le⟩
  have hSum := integral_biUnion_finset D hOpen hDisj
    (fun J hJD => hInt.mono_set (hSub J hJD))
  have hArea : ∫ x in T.val.oneDimClosedCell, f x ∂volume =
      ∑ J ∈ D, ∫ x in O J, f x ∂volume := by
    rw [← hSum]
    exact setIntegral_congr_set
      (oneDimCellDescendants_open_ae_eq_internal href T).symm
  rw [cellLp_norm_sq_integral, show (fun x => (g x) ^ 2) = f from rfl, hArea]
  rw [← Finset.sum_attach D]
  apply Finset.sum_congr rfl
  intro J hJ
  have hmem : J.val ∈ D := J.property
  have hsub : J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell :=
    (Finset.mem_filter.mp (show J.val ∈ U.cells.toFinset.filter
      (fun A => A.oneDimClosedCell ⊆ T.val.oneDimClosedCell) from hmem)).2
  let r := oneDimSubcellL2RestrictionInternal T.val J.val hsub g
  have hr := oneDimSubcellL2RestrictionInternal_ae T.val J.val hsub g
  have hNorm : ‖r‖ ^ 2 = ∫ x in J.val.oneDimClosedCell, f x ∂volume := by
    rw [cellLp_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    change r x = g x at hx
    exact congrArg (fun z : ℝ => z ^ 2) hx
  change (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
    J.val.left < x 0 ∧ x 0 < J.val.right}, f x ∂volume) = _
  rw [setIntegral_congr_set (oneDimFE_openCell_ae_eq_closedCell J.val), ← hNorm]

end SpaceTimeOptimality.Optimality
