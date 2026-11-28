module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpace
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellCompact
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Equality of scalar representatives almost everywhere on the spatial
domain remains equality almost everywhere on an actual physical cell. -/
theorem oneDimFE_ae_restrict_cell_congr
    (domain T : SpatialInterval)
    {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hfg : f =ᵐ[volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))] g)
    (q : Polynomial ℝ) :
    (∀ᵐ x ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.oneDimClosedCell), f x = q.eval (x 0)) ↔
      (∀ᵐ x ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.oneDimClosedCell), g x = q.eval (x 0)) := by
  have hfg' : f =ᵐ[((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      T.oneDimClosedCell)] g := hfg.filter_mono ae_restrict_le
  constructor
  · intro hf
    filter_upwards [hf, hfg'] with x hfx hfgx
    exact hfgx.symm.trans hfx
  · intro hg
    filter_upwards [hg, hfg'] with x hgx hfgx
    exact hfgx.trans hgx

/-- The entire cellwise degree-`p` predicate is independent of which
representative of the same spatial `L²` class is used. -/
theorem oneDimFE_polynomial_representative_congr
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hfg : f =ᵐ[volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))] g) :
    (∀ T ∈ M.cells, ∃ q : Polynomial.degreeLT ℝ (p.val + 1),
      ∀ᵐ x ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.oneDimClosedCell), f x = q.1.eval (x 0)) ↔
    (∀ T ∈ M.cells, ∃ q : Polynomial.degreeLT ℝ (p.val + 1),
      ∀ᵐ x ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.oneDimClosedCell), g x = q.1.eval (x 0)) := by
  constructor
  · intro hf T hT
    obtain ⟨q, hq⟩ := hf T hT
    exact ⟨q, (oneDimFE_ae_restrict_cell_congr domain T hfg q.1).mp hq⟩
  · intro hg T hT
    obtain ⟨q, hq⟩ := hg T hT
    exact ⟨q, (oneDimFE_ae_restrict_cell_congr domain T hfg q.1).mpr hq⟩

/-- A single coordinate fiber in one-dimensional Euclidean space is a
volume-null singleton. -/
theorem oneDimFE_endpoint_volume_zero (a : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x 0 = a} = 0 := by
  have hset : {x : EuclideanSpace ℝ (Fin 1) | x 0 = a} =
      {WithLp.toLp 2 (fun _ : Fin 1 => a)} := by
    ext x
    constructor
    · intro hx
      apply PiLp.ext
      intro i
      fin_cases i
      exact hx
    · intro hx
      simpa only [Set.mem_singleton_iff] using hx ▸ rfl
  rw [hset]
  exact measure_singleton _

/-- The strict coordinate interval is the topological interior of the
physical closed cell. -/
theorem oneDimFE_openCell_eq_interior (T : SpatialInterval) :
    {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right} =
      interior T.oneDimClosedCell := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph
  have hcell : T.oneDimClosedCell = e ⁻¹' Set.Icc T.left T.right := by
    ext x
    simp [SpatialInterval.oneDimClosedCell, e, Set.mem_Icc]
  rw [hcell, ← e.preimage_interior, interior_Icc]
  ext x
  simp [e, Set.mem_Ioo]

/-- An actual closed one-dimensional physical cell differs from its open
interior only at its two volume-null endpoints. -/
theorem oneDimFE_openCell_ae_eq_closedCell (T : SpatialInterval) :
    {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right} =ᵐ[volume]
      T.oneDimClosedCell := by
  rw [ae_eq_set]
  constructor
  · have hsub :
        {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right} ⊆
          T.oneDimClosedCell := by
      intro x hx
      exact ⟨hx.1.le, hx.2.le⟩
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  · have hsub : T.oneDimClosedCell \
        {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right} ⊆
          {x : EuclideanSpace ℝ (Fin 1) | x 0 = T.left} ∪
            {x : EuclideanSpace ℝ (Fin 1) | x 0 = T.right} := by
      intro x hx
      rcases hx with ⟨hclosed, hopen⟩
      change T.left ≤ x 0 ∧ x 0 ≤ T.right at hclosed
      change ¬ (T.left < x 0 ∧ x 0 < T.right) at hopen
      rcases hclosed with ⟨hl, hr⟩
      rcases not_and_or.mp hopen with hleft | hright
      · exact Or.inl (le_antisymm (le_of_not_gt hleft) hl)
      · exact Or.inr (le_antisymm hr (le_of_not_gt hright))
    exact measure_mono_null hsub
      (measure_union_null (oneDimFE_endpoint_volume_zero T.left)
        (oneDimFE_endpoint_volume_zero T.right))

/-- The almost-everywhere polynomial predicate is identical on the closed
physical cell and its open interior, also after restricting to the domain. -/
theorem oneDimFE_ae_closedCell_iff_openCell
    (domain T : SpatialInterval) {P : EuclideanSpace ℝ (Fin 1) → Prop} :
    (∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      T.oneDimClosedCell), P x) ↔
    (∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right}), P x) := by
  have h := (oneDimFE_openCell_ae_eq_closedCell T).filter_mono
    (ae_restrict_le (μ := volume)
      (s := (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))))
  exact (ae_restrict_congr_set h).symm

/-- The same comparison stated with the topological interior of the
physical closed cell. -/
theorem oneDimFE_ae_closedCell_iff_interior
    (domain T : SpatialInterval) {P : EuclideanSpace ℝ (Fin 1) → Prop} :
    (∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      T.oneDimClosedCell), P x) ↔
    (∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      (interior T.oneDimClosedCell)), P x) := by
  rw [← oneDimFE_openCell_eq_interior T]
  exact oneDimFE_ae_closedCell_iff_openCell domain T

end SpaceTimeOptimality.Optimality
