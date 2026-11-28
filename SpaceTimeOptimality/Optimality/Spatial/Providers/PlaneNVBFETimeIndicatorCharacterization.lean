module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeIndicatorValue

/-! Complete source characterization of the actual slab finite-element temporal
indicator, specialized from the bounded physical scalar characterization. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- Every candidate satisfies the full physical relation exactly when it equals
the named FE value, with the original load restricted internally to refined slabs. -/
theorem planeNVBFETimeIndicatorSq_characterization :
    ∀ {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
      (I₀ I : TimePartition T) (j : ℕ)
      (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ I)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
      (i : Fin I.slabCount)
      (B : planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i)
      (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f) (η : NNReal),
      IsHeatPhysicalSourceTemporalIndicatorSqInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω I j i
        ⟨planeNVBFETimeAmbientPolynomialInternal I j M p i B, by
          intro m hm
          change (planeNVBConformingFESubmoduleInternal p (M i)).subtype (B.val.coeff m) = 0
          rw [B.property.1 m hm, map_zero]⟩ f η ↔
        η = planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i B f hf := by
  intro Ω r a hΩ T I₀ I j hI M p i B f hf η
  exact SpaceTimeOptimality.Optimality.heatPhysicalSourceTemporalIndicatorSq_characterization
    ⟨2, Nat.zero_lt_succ 1⟩ Ω I j i
    ⟨planeNVBFETimeAmbientPolynomialInternal I j M p i B, by
      intro m hm
      change (planeNVBConformingFESubmoduleInternal p (M i)).subtype (B.val.coeff m) = 0
      rw [B.property.1 m hm, map_zero]⟩ f (hf.of_refinement_internal hI) η

end SpaceTimeOptimality.Optimality.Provider
