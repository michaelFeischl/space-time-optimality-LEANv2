module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2FiniteDimensional
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellCompact
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A real polynomial is bounded on a compact physical one-dimensional cell. -/
theorem oneDimFE_polynomial_bound_on_cell
    (T : SpatialInterval) (q : Polynomial ℝ) :
    ∃ C : ℝ, ∀ x ∈ T.oneDimClosedCell, ‖q.eval (x 0)‖ ≤ C := by
  have hcontinuous : Continuous
      (fun x : EuclideanSpace ℝ (Fin 1) => q.eval (x 0)) :=
    q.continuous.comp (PiLp.continuous_apply (p := 2)
      (β := fun _ : Fin 1 => ℝ) 0)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (T.oneDimClosedCell_isCompact.image hcontinuous).isBounded
  refine ⟨C, ?_⟩
  intro x hx
  exact hC _ (Set.mem_image_of_mem _ hx)

/-- Every member of the conforming one-dimensional FE space has an
essential norm bound in the actual restricted-volume spatial `L²` class. -/
theorem oneDimConformingFESpace_ae_norm_bounded
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, by decide⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M) :
    ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))),
      ‖(let f : Lp ℝ 2 (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
        f x)‖ ≤ C := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  let cells : Finset SpatialInterval := M.cells.toFinset
  have hcellBound : ∀ T ∈ cells, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ x ∂μ.restrict T.oneDimClosedCell,
        ‖(let f : Lp ℝ 2 μ := u.value.val; f x)‖ ≤ C := by
    intro T hT
    obtain ⟨q, hq⟩ := hu T (List.mem_toFinset.mp hT)
    obtain ⟨C, hC⟩ := oneDimFE_polynomial_bound_on_cell T q.1
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    have hmem : ∀ᵐ x ∂μ.restrict T.oneDimClosedCell, x ∈ T.oneDimClosedCell :=
      ae_restrict_mem T.oneDimClosedCell_measurableSet
    filter_upwards [hq, hmem] with x hqx hx
    rw [hqx]
    exact (hC x hx).trans (le_max_left _ _)
  let C : SpatialInterval → ℝ := fun T =>
    if hT : T ∈ cells then Classical.choose (hcellBound T hT) else 0
  have hC : ∀ T ∈ cells, 0 ≤ C T ∧
      ∀ᵐ x ∂μ.restrict T.oneDimClosedCell,
        ‖(let f : Lp ℝ 2 μ := u.value.val; f x)‖ ≤ C T := by
    intro T hT
    simpa only [C, dite_eq_left hT] using Classical.choose_spec (hcellBound T hT)
  let B : ℝ := ∑ T ∈ cells, C T
  have hB : ∀ T ∈ cells, C T ≤ B := by
    intro T hT
    exact Finset.single_le_sum (fun U hU => (hC U hU).1) hT
  refine ⟨B, oneDimFE_ae_of_ae_on_cells domain rootCount M ?_⟩
  intro T hT
  have hT' : T ∈ cells := List.mem_toFinset.mpr hT
  exact (hC T hT').2.mono fun _ hx => hx.trans (hB T hT')

/-- The one-dimensional FE `L²` value has an `L∞` class under the
actual restricted-domain measure, without any added boundedness premise. -/
theorem oneDimConformingFESpace_memLp_top
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, by decide⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) =>
      (let f : Lp ℝ 2 (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
        f x)) ⊤
      (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨C, hC⟩ := oneDimConformingFESpace_ae_norm_bounded
    domain rootCount p M u hu
  exact memLp_top_of_bound (Lp.aestronglyMeasurable u.value.val) C hC

/-- Any representative of the same restricted-domain `L²` class is also
essentially bounded; the result does not depend on `Lp`'s chosen representative. -/
theorem oneDimConformingFESpace_memLp_top_of_ae_eq
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, by decide⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hg : g =ᵐ[volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))]
      (fun x =>
        (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
          f x))) :
    MemLp g ⊤ (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have hgm : AEStronglyMeasurable g
      (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    (Lp.aestronglyMeasurable u.value.val).congr hg.symm
  apply (oneDimConformingFESpace_memLp_top domain rootCount p M u hu).congr_norm hgm
  filter_upwards [hg] with x hx
  exact congrArg norm hx.symm

end SpaceTimeOptimality.Optimality
