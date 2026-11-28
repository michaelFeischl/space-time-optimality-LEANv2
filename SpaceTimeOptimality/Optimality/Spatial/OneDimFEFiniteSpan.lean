module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2FiniteDimensional
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEIndicatorMonomials
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERepresentativeAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Polynomial.Basic

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- On a different physical leaf, a cell's indicator monomial vanishes almost everywhere. -/
theorem oneDimFEIndicatorMonomial_ae_on_other_cell
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount)
    (T U : SpatialInterval) (hT : T ∈ M.cells) (hU : U ∈ M.cells)
    (hTU : T ≠ U) (j : ℕ) :
    ∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      U.oneDimClosedCell),
      (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        oneDimFEIndicatorMonomial domain T j; f x) = 0 := by
  apply (oneDimFE_ae_closedCell_iff_openCell domain U).2
  have hsub :
      {x : EuclideanSpace ℝ (Fin 1) | U.left < x 0 ∧ x 0 < U.right} ⊆
        T.oneDimClosedCellᶜ := by
    intro x hx hTx
    have hUx : x 0 ∈ Set.Icc U.left U.right := ⟨hx.1.le, hx.2.le⟩
    rcases M.cells_intersection_endpoint T U hT hU hTU (x 0) hTx hUx with h | h
    · exact (ne_of_gt hx.1) (h.2.trans h.1)
    · exact (ne_of_lt hx.2) h.2
  exact ae_restrict_of_ae_restrict_of_subset hsub
    (oneDimFEIndicatorMonomial_ae_off_cell domain T j)

/-- The ambient `L²` class represented by a local polynomial supported on one cell. -/
private noncomputable def oneDimFECellCombination
    (domain T : SpatialInterval) (p : {q : ℕ // 1 ≤ q})
    (q : Polynomial.degreeLT ℝ (p.val + 1)) :
    SpatialL2 ⟨1, by decide⟩ domain.openDomain :=
  ∑ j : Fin (p.val + 1),
    (Polynomial.degreeLTEquiv ℝ (p.val + 1) q j) •
      oneDimFEIndicatorMonomial domain T j

/-- The local combination agrees with its polynomial on the supporting cell. -/
private theorem oneDimFECellCombination_ae_on_cell
    (domain T : SpatialInterval) (p : {q : ℕ // 1 ≤ q})
    (q : Polynomial.degreeLT ℝ (p.val + 1)) :
    ∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      T.oneDimClosedCell),
      (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        oneDimFECellCombination domain T p q; f x) = q.1.eval (x 0) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  let c : Fin (p.val + 1) → ℝ := Polynomial.degreeLTEquiv ℝ (p.val + 1) q
  have hsum := (Lp.coeFn_fun_finsetSum
    (Finset.univ : Finset (Fin (p.val + 1)))
    (fun j => c j • oneDimFEIndicatorMonomial domain T j)).filter_mono
      (ae_restrict_le (μ := μ) (s := T.oneDimClosedCell))
  have hterms : ∀ j : Fin (p.val + 1),
      (fun x : EuclideanSpace ℝ (Fin 1) =>
        (let f : Lp ℝ 2 μ := c j • oneDimFEIndicatorMonomial domain T j; f x))
      =ᵐ[μ.restrict T.oneDimClosedCell]
      (fun x => c j * (x 0) ^ (j : ℕ)) := by
    intro j
    have hs := (Lp.coeFn_smul (c j)
      (oneDimFEIndicatorMonomial domain T j)).filter_mono
        (ae_restrict_le (μ := μ) (s := T.oneDimClosedCell))
    have hi := oneDimFEIndicatorMonomial_ae_on_cell domain T j
    filter_upwards [hs, hi] with x hsx hix
    exact hsx.trans (congrArg (c j * ·) hix)
  have hpoint : ∀ᵐ x ∂μ.restrict T.oneDimClosedCell,
      (∑ j : Fin (p.val + 1),
        (let f : Lp ℝ 2 μ := c j • oneDimFEIndicatorMonomial domain T j; f x)) =
      ∑ j : Fin (p.val + 1), c j * (x 0) ^ (j : ℕ) := by
    have hall := (Filter.eventually_all (ι := Fin (p.val + 1))).2 hterms
    filter_upwards [hall] with x hx
    exact Finset.sum_congr rfl (fun j _ => hx j)
  filter_upwards [hsum, hpoint] with x hsx hpx
  change (let f : Lp ℝ 2 μ := oneDimFECellCombination domain T p q;
    f x) = q.1.eval (x 0)
  rw [show q.1.eval (x 0) = ∑ j : Fin (p.val + 1), c j * (x 0) ^ (j : ℕ) from
    Polynomial.eval_eq_sum_degreeLTEquiv q.2 (x 0)]
  exact hsx.trans hpx

/-- The local combination vanishes on each other physical cell. -/
private theorem oneDimFECellCombination_ae_on_other_cell
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (T U : SpatialInterval) (hT : T ∈ M.cells) (hU : U ∈ M.cells)
    (hTU : T ≠ U) (q : Polynomial.degreeLT ℝ (p.val + 1)) :
    ∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      U.oneDimClosedCell),
      (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        oneDimFECellCombination domain T p q; f x) = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  let c : Fin (p.val + 1) → ℝ := Polynomial.degreeLTEquiv ℝ (p.val + 1) q
  have hsum := (Lp.coeFn_fun_finsetSum
    (Finset.univ : Finset (Fin (p.val + 1)))
    (fun j => c j • oneDimFEIndicatorMonomial domain T j)).filter_mono
      (ae_restrict_le (μ := μ) (s := U.oneDimClosedCell))
  have hterms : ∀ j : Fin (p.val + 1),
      (fun x : EuclideanSpace ℝ (Fin 1) =>
        (let f : Lp ℝ 2 μ := c j • oneDimFEIndicatorMonomial domain T j; f x))
      =ᵐ[μ.restrict U.oneDimClosedCell] (fun _ => (0 : ℝ)) := by
    intro j
    have hs := (Lp.coeFn_smul (c j)
      (oneDimFEIndicatorMonomial domain T j)).filter_mono
        (ae_restrict_le (μ := μ) (s := U.oneDimClosedCell))
    have hi := oneDimFEIndicatorMonomial_ae_on_other_cell domain rootCount M
      T U hT hU hTU j
    filter_upwards [hs, hi] with x hsx hix
    dsimp only at hix
    simp only [Pi.smul_apply, smul_eq_mul, hix, mul_zero] at hsx
    convert hsx using 1; with_unfolding_all rfl
  have hpoint : ∀ᵐ x ∂μ.restrict U.oneDimClosedCell,
      (∑ j : Fin (p.val + 1),
        (let f : Lp ℝ 2 μ := c j • oneDimFEIndicatorMonomial domain T j; f x)) = 0 := by
    have hall := (Filter.eventually_all (ι := Fin (p.val + 1))).2 hterms
    filter_upwards [hall] with x hx
    simpa only [Finset.sum_const_zero] using
      (Finset.sum_congr rfl (fun j _ => hx j) :
        (∑ j : Fin (p.val + 1),
          (let f : Lp ℝ 2 μ := c j • oneDimFEIndicatorMonomial domain T j; f x)) =
        ∑ _j : Fin (p.val + 1), (0 : ℝ))
  filter_upwards [hsum, hpoint] with x hsx hpx
  change (let f : Lp ℝ 2 μ := oneDimFECellCombination domain T p q; f x) = 0
  exact hsx.trans hpx

/-- The finite ambient family indexed by physical leaves and degree-`p` monomials. -/
noncomputable def oneDimFEIndicatorGenerators
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    Finset (SpatialL2 ⟨1, by decide⟩ domain.openDomain) := by
  classical
  exact M.cells.toFinset.biUnion fun T =>
    (Finset.univ : Finset (Fin (p.val + 1))).image
      (fun j : Fin (p.val + 1) => oneDimFEIndicatorMonomial domain T j)

/-- The sum of the local polynomial combinations over all physical leaves. -/
private noncomputable def oneDimFEGlobalCombination
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (q : SpatialInterval → Polynomial.degreeLT ℝ (p.val + 1)) :
    SpatialL2 ⟨1, by decide⟩ domain.openDomain := by
  classical
  exact ∑ T ∈ M.cells.toFinset, oneDimFECellCombination domain T p (q T)

/-- Every finite global combination lies in the span of the explicit finite family. -/
private theorem oneDimFEGlobalCombination_mem_span
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (q : SpatialInterval → Polynomial.degreeLT ℝ (p.val + 1)) :
    oneDimFEGlobalCombination domain rootCount p M q ∈
      Submodule.span ℝ (oneDimFEIndicatorGenerators domain rootCount p M : Set _) := by
  classical
  unfold oneDimFEGlobalCombination
  apply Submodule.sum_mem
  intro T hT
  unfold oneDimFECellCombination
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  apply Submodule.subset_span
  change oneDimFEIndicatorMonomial domain T j ∈
    oneDimFEIndicatorGenerators domain rootCount p M
  unfold oneDimFEIndicatorGenerators
  apply Finset.mem_biUnion.mpr
  refine ⟨T, hT, Finset.mem_image.mpr ?_⟩
  exact ⟨j, Finset.mem_univ _, rfl⟩

/-- The global finite combination has the prescribed degree-`p` polynomial on every leaf. -/
private theorem oneDimFEGlobalCombination_ae_on_cell
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (q : SpatialInterval → Polynomial.degreeLT ℝ (p.val + 1))
    (U : SpatialInterval) (hU : U ∈ M.cells) :
    ∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      U.oneDimClosedCell),
      (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        oneDimFEGlobalCombination domain rootCount p M q; f x) =
        (q U).1.eval (x 0) := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  let cells : Finset SpatialInterval := M.cells.toFinset
  have hsum := (Lp.coeFn_fun_finsetSum cells
    (fun T => oneDimFECellCombination domain T p (q T))).filter_mono
      (ae_restrict_le (μ := μ) (s := U.oneDimClosedCell))
  have hterms : ∀ T ∈ cells,
      ∀ᵐ x ∂μ.restrict U.oneDimClosedCell,
        (let f : Lp ℝ 2 μ := oneDimFECellCombination domain T p (q T); f x) =
          if T = U then (q U).1.eval (x 0) else 0 := by
    intro T hT
    by_cases hTU : T = U
    · subst T
      simpa only [ite_true] using oneDimFECellCombination_ae_on_cell domain U p (q U)
    · have hT' : T ∈ M.cells := List.mem_toFinset.mp hT
      simpa only [hTU, ite_false] using oneDimFECellCombination_ae_on_other_cell
        domain rootCount p M T U hT' hU hTU (q T)
  have hpoint : ∀ᵐ x ∂μ.restrict U.oneDimClosedCell,
      (∑ T ∈ cells,
        (let f : Lp ℝ 2 μ := oneDimFECellCombination domain T p (q T); f x)) =
          (q U).1.eval (x 0) := by
    have hall := (Finset.eventually_all cells).2 hterms
    filter_upwards [hall] with x hx
    calc
      (∑ T ∈ cells,
        (let f : Lp ℝ 2 μ := oneDimFECellCombination domain T p (q T); f x)) =
          ∑ T ∈ cells, if T = U then (q U).1.eval (x 0) else 0 :=
            Finset.sum_congr rfl (fun T hT => hx T hT)
      _ = (q U).1.eval (x 0) := by simp [cells, List.mem_toFinset.mpr hU]
  filter_upwards [hsum, hpoint] with x hsx hpx
  change (let f : Lp ℝ 2 μ := oneDimFEGlobalCombination domain rootCount p M q;
    f x) = (q U).1.eval (x 0)
  exact hsx.trans hpx

/-- Every spatial `L²` class with the cellwise degree-`p` property is in the
finite ambient indicator-monomial span. -/
theorem oneDimFE_mem_indicator_span_of_cell_polynomials
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (f : SpatialL2 ⟨1, by decide⟩ domain.openDomain)
    (hf : ∀ T ∈ M.cells,
      ∃ q : Polynomial.degreeLT ℝ (p.val + 1),
        ∀ᵐ x ∂((volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
          T.oneDimClosedCell),
          (let ff : Lp ℝ 2 (volume.restrict
            (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := f; ff x) =
            q.1.eval (x 0)) :
    f ∈ Submodule.span ℝ
      (oneDimFEIndicatorGenerators domain rootCount p M : Set _) := by
  classical
  let q : SpatialInterval → Polynomial.degreeLT ℝ (p.val + 1) := fun T =>
    if hT : T ∈ M.cells then Classical.choose (hf T hT) else 0
  have hq : ∀ T ∈ M.cells,
      ∀ᵐ x ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.oneDimClosedCell),
        (let ff : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := f; ff x) =
          (q T).1.eval (x 0) := by
    intro T hT
    simpa only [q, dite_eq_left hT] using Classical.choose_spec (hf T hT)
  have heq : f = oneDimFEGlobalCombination domain rootCount p M q := by
    apply oneDimFE_L2_ext_of_ae_on_cells domain rootCount M
    intro T hT
    have hglobal := oneDimFEGlobalCombination_ae_on_cell
      domain rootCount p M q T hT
    filter_upwards [hq T hT, hglobal] with x hfx hgx
    exact hfx.trans hgx.symm
  rw [heq]
  exact oneDimFEGlobalCombination_mem_span domain rootCount p M q

/-- The literal conforming FE `L²` image lies in a finite ambient span. -/
theorem oneDimConformingFESpaceL2Submodule_le_indicator_span
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    oneDimConformingFESpaceL2Submodule domain rootCount p M ≤
      Submodule.span ℝ (oneDimFEIndicatorGenerators domain rootCount p M : Set _) := by
  intro f hf
  have hf' : f ∈ oneDimConformingFESpaceL2 domain rootCount p M := by
    rw [← oneDimConformingFESpaceL2Submodule_coe]
    exact hf
  obtain ⟨u, hu, rfl⟩ := hf'
  apply oneDimFE_mem_indicator_span_of_cell_polynomials
  exact hu

/-- The exact conforming one-dimensional FE `L²` image is finite-dimensional. -/
theorem oneDimConformingFESpaceL2Submodule_finiteDimensional
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    FiniteDimensional ℝ (oneDimConformingFESpaceL2Submodule domain rootCount p M) := by
  let G := oneDimFEIndicatorGenerators domain rootCount p M
  have hfinite : Set.Finite (G : Set (SpatialL2 ⟨1, by decide⟩ domain.openDomain)) :=
    G.finite_toSet
  letI : FiniteDimensional ℝ (Submodule.span ℝ (G : Set _)) :=
    FiniteDimensional.span_of_finite
      (V := SpatialL2 ⟨1, by decide⟩ domain.openDomain) ℝ hfinite
  exact Submodule.finiteDimensional_of_le
    (oneDimConformingFESpaceL2Submodule_le_indicator_span domain rootCount p M)

end SpaceTimeOptimality.Optimality
