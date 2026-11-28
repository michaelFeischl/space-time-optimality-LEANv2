module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellCompact
public import Mathlib.MeasureTheory.Measure.Restrict

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- An almost-everywhere property on every physical leaf holds on the whole
open domain.  This is the finite-cover step needed to identify piecewise
polynomial `L²` classes from their cellwise data. -/
theorem oneDimFE_ae_of_ae_on_cells
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount)
    {P : EuclideanSpace ℝ (Fin 1) → Prop}
    (hP : ∀ T ∈ M.cells,
      ∀ᵐ x ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.oneDimClosedCell), P x) :
    ∀ᵐ x ∂(volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))), P x := by
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := domain.openDomain
  let cells : Finset SpatialInterval := M.cells.toFinset
  let U : Set (EuclideanSpace ℝ (Fin 1)) :=
    ⋃ T ∈ cells, T.oneDimClosedCell
  have hcover : Ω ⊆ U := by
    intro x hx
    have hx' : x 0 ∈ Set.Icc domain.left domain.right :=
      ⟨hx.1.le, hx.2.le⟩
    obtain ⟨T, hT, hcell⟩ := (M.cells_cover_iff (x 0)).mp hx'
    refine Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_toFinset.mpr hT
    · exact hcell
  have hΩ : MeasurableSet Ω := domain.openDomain.isOpen.measurableSet
  have hmem : ∀ᵐ x ∂(volume.restrict Ω), x ∈ U :=
    (ae_restrict_mem hΩ).mono (fun x hx => hcover hx)
  have hmeasure : (volume.restrict Ω).restrict U = volume.restrict Ω :=
    Measure.restrict_eq_self_of_ae_mem hmem
  have hcells : ∀ᵐ x ∂((volume.restrict Ω).restrict U), P x := by
    rw [show U = ⋃ T ∈ cells, T.oneDimClosedCell from rfl]
    exact (ae_restrict_biUnion_finset_iff
      (μ := volume.restrict Ω) (fun T : SpatialInterval => T.oneDimClosedCell)
      cells P).2 (by
        intro T hT
        exact hP T (List.mem_toFinset.mp hT))
  simpa only [hmeasure] using hcells

/-- Equality on all physical cells determines a spatial `L²` class. -/
theorem oneDimFE_L2_ext_of_ae_on_cells
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount)
    {f g : SpatialL2 ⟨1, by decide⟩ domain.openDomain}
    (hfg : ∀ T ∈ M.cells,
      ∀ᵐ x ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.oneDimClosedCell),
        (let ff : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := f; ff x) =
          (let gg : Lp ℝ 2 (volume.restrict
            (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := g; gg x)) :
    f = g := by
  apply Lp.ext
  exact oneDimFE_ae_of_ae_on_cells domain rootCount M hfg

/-- A family of local degree-`p` polynomial representatives determines at most
one global spatial `L²` class on the physical mesh. -/
theorem oneDimFE_L2_eq_of_same_cell_polynomials
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    {f g : SpatialL2 ⟨1, by decide⟩ domain.openDomain}
    (hfg : ∀ T ∈ M.cells,
      ∃ q : Polynomial.degreeLT ℝ (p.val + 1),
        (∀ᵐ x ∂((volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
          T.oneDimClosedCell),
          (let ff : Lp ℝ 2 (volume.restrict
            (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := f; ff x) =
            q.1.eval (x 0)) ∧
        (∀ᵐ x ∂((volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
          T.oneDimClosedCell),
          (let gg : Lp ℝ 2 (volume.restrict
            (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := g; gg x) =
            q.1.eval (x 0))) : f = g := by
  apply oneDimFE_L2_ext_of_ae_on_cells domain rootCount M
  intro T hT
  obtain ⟨q, hf, hg⟩ := hfg T hT
  filter_upwards [hf, hg] with x hfx hgx
  exact hfx.trans hgx.symm

end SpaceTimeOptimality.Optimality
