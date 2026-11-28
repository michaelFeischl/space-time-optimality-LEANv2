module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellCompact
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A degree-`j` coordinate monomial, extended by zero outside a physical cell. -/
@[expose] noncomputable def oneDimFEIndicatorMonomialFun
    (T : SpatialInterval) (j : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  T.oneDimClosedCell.indicator (fun x => (x 0) ^ j)

/-- The compact physical cell bounds its indicator monomial in every `Lᵖ`. -/
theorem oneDimFEIndicatorMonomialFun_memLp
    (domain T : SpatialInterval) (j : ℕ) :
    MemLp (oneDimFEIndicatorMonomialFun T j) 2
      (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  have hcontinuous : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => (x 0) ^ j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 => ℝ) 0).pow j
  have hmeas : AEStronglyMeasurable (oneDimFEIndicatorMonomialFun T j) μ := by
    exact (hcontinuous.measurable.indicator T.oneDimClosedCell_measurableSet).aestronglyMeasurable
  have hcompact : HasCompactSupport (oneDimFEIndicatorMonomialFun T j) := by
    apply HasCompactSupport.of_support_subset_isCompact T.oneDimClosedCell_isCompact
    intro x hx
    by_contra hnot
    have hzero : oneDimFEIndicatorMonomialFun T j x = 0 := by
      simp [oneDimFEIndicatorMonomialFun, Set.indicator_of_notMem hnot]
    exact hx hzero
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (T.oneDimClosedCell_isCompact.image hcontinuous).isBounded
  have hbound : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖oneDimFEIndicatorMonomialFun T j x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ T.oneDimClosedCell
    · rw [oneDimFEIndicatorMonomialFun, Set.indicator_of_mem hx]
      exact (hC _ (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [oneDimFEIndicatorMonomialFun, Set.indicator_of_notMem hx, norm_zero]
      exact le_max_right _ _
  exact hcompact.memLp_of_bound hmeas (max C 0) (Filter.Eventually.of_forall hbound)

/-- The global restricted-volume `L²` class of one physical-cell monomial. -/
noncomputable def oneDimFEIndicatorMonomial
    (domain T : SpatialInterval) (j : ℕ) :
    SpatialL2 ⟨1, by decide⟩ domain.openDomain :=
  (oneDimFEIndicatorMonomialFun_memLp domain T j).toLp

/-- On its cell, the indicator class equals the coordinate monomial almost everywhere. -/
theorem oneDimFEIndicatorMonomial_ae_on_cell
    (domain T : SpatialInterval) (j : ℕ) :
    ∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      T.oneDimClosedCell),
      (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        oneDimFEIndicatorMonomial domain T j; f x) = (x 0) ^ j := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  have hcoe := (oneDimFEIndicatorMonomialFun_memLp domain T j).coeFn_toLp
  have hcoe' := hcoe.filter_mono (ae_restrict_le (μ := μ) (s := T.oneDimClosedCell))
  have hmem : ∀ᵐ x ∂μ.restrict T.oneDimClosedCell, x ∈ T.oneDimClosedCell :=
    ae_restrict_mem T.oneDimClosedCell_measurableSet
  filter_upwards [hcoe', hmem] with x he hx
  exact he.trans (by simp [oneDimFEIndicatorMonomialFun, Set.indicator_of_mem hx])

/-- Off its cell, the indicator class vanishes almost everywhere. -/
theorem oneDimFEIndicatorMonomial_ae_off_cell
    (domain T : SpatialInterval) (j : ℕ) :
    ∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      T.oneDimClosedCellᶜ),
      (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        oneDimFEIndicatorMonomial domain T j; f x) = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  have hcoe := (oneDimFEIndicatorMonomialFun_memLp domain T j).coeFn_toLp
  have hcoe' := hcoe.filter_mono (ae_restrict_le (μ := μ) (s := T.oneDimClosedCellᶜ))
  have hmem : ∀ᵐ x ∂μ.restrict T.oneDimClosedCellᶜ, x ∈ T.oneDimClosedCellᶜ :=
    ae_restrict_mem T.oneDimClosedCell_measurableSet.compl
  filter_upwards [hcoe', hmem] with x he hx
  exact he.trans (by simp [oneDimFEIndicatorMonomialFun, Set.indicator_of_notMem hx])

end SpaceTimeOptimality.Optimality
