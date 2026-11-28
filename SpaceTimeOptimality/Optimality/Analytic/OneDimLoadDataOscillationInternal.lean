module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSlabDataOscillation
public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDerivativeOnRefinedSlabsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatDualRieszInnerInternal

/-! The scalar data term d(I) on a generated physical one-dimensional slab.
The load enters the spatial dual through the L² pivot. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Explicit physical scale and orthogonal projection for refinement estimates. -/
theorem heatSlabDataOscillationInternal_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b) (g : Lp E 2 (volume.restrict (Ioo a b))) :
    heatSlabDataOscillationInternal j a b hab g =
      (b - a)^2 * ‖g - heatHilbertSlabPolynomialProjection_internal j a b hab g‖^2 := rfl

theorem heatSlabDataOscillationInternal_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b) (g : Lp E 2 (volume.restrict (Ioo a b))) :
    0 ≤ heatSlabDataOscillationInternal j a b hab g :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The local source profile d(I) exists uniquely from the initial-slab H¹
regularity of the given model load. Every witness uses degree k−2. -/
theorem oneDimLoadDataOscillation_existsUnique_on_reachable_slab
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (k : {q : ℕ // 2 ≤ q})
    (Q₀ Q : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ : Q₀.Reachable k Q)
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) :=
      spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) := by
      unfold SpatialH10Dual
      infer_instance
    let v := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1, by decide⟩ domain.openDomain (load t)
    (∀ j : Fin Q₀.time.slabCount, ∃ g,
      HasSlabLoadDerivativeInternal v (Q₀.time.cut j.castSucc) (Q₀.time.cut j.succ) g) →
    ∀ i : Fin Q.time.slabCount, ∃! x : ℝ, ∃ g,
      HasSlabLoadDerivativeInternal v (Q.time.cut i.castSucc) (Q.time.cut i.succ) g ∧
      x = heatSlabDataOscillationInternal (k.val - 2) _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) g := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) :=
    spatialH10DualRieszInnerInternal _ _
  letI : CompleteSpace (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) := by
    unfold SpatialH10Dual
    infer_instance
  intro v hreg i
  obtain ⟨g,hg,hu⟩ :=
    oneDimLoadDerivative_existsUnique_on_reachable_slab domain rootCount tEnd k Q₀ Q hQ load hreg i
  exact ⟨_, ⟨g,hg,rfl⟩, fun _ ⟨g',hg',hx⟩ => by rw [hx, hu g' hg']⟩

end SpaceTimeOptimality.Optimality
