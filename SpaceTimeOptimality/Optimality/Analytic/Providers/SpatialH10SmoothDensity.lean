module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Complete
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Smooth compactly supported values are dense in the source gradient norm
on the nominal zero-boundary spatial Sobolev carrier. -/
theorem spatialH10SmoothGraphDense
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    Dense {u : SpatialH10 n Ω |
      ∃ φ : SpatialTestFunction n Ω,
        (u.value.val, u.gradient n Ω) = spatialSmoothGraph n Ω φ} := by
  let g : SpatialTestFunction n Ω → spatialGraphClosedSubmodule n Ω := fun φ =>
    ⟨spatialSmoothGraph n Ω φ, by
      change spatialSmoothGraph n Ω φ ∈
        (spatialGraphClosedSubmodule n Ω :
          Set (SpatialL2 n Ω × SpatialVectorL2 n Ω))
      rw [spatialGraphClosedSubmodule_coe n Ω]
      change spatialSmoothGraph n Ω φ ∈
        closure (Set.range (spatialSmoothGraph n Ω))
      exact subset_closure (Set.mem_range_self φ)⟩
  have hg : DenseRange g := by
    change Dense (Set.range g)
    rw [Subtype.dense_iff]
    intro p hp
    change (p : SpatialL2 n Ω × SpatialVectorL2 n Ω) ∈
      closure ((fun x : spatialGraphClosedSubmodule n Ω =>
        (x.val : SpatialL2 n Ω × SpatialVectorL2 n Ω)) '' Set.range g)
    have hval : (fun x : spatialGraphClosedSubmodule n Ω =>
        (x.val : SpatialL2 n Ω × SpatialVectorL2 n Ω)) '' Set.range g =
        Set.range (spatialSmoothGraph n Ω) := by
      ext x
      constructor
      · rintro ⟨z, ⟨φ, rfl⟩, rfl⟩
        exact ⟨φ, rfl⟩
      · rintro ⟨φ, rfl⟩
        exact ⟨g φ, ⟨φ, rfl⟩, rfl⟩
    rw [hval]
    rw [spatialGraphClosedSubmodule_coe n Ω] at hp
    exact hp
  let eₗ := spatialH10GraphLinearEquiv n Ω
  let f : spatialGraphClosedSubmodule n Ω →L[ℝ] SpatialH10 n Ω :=
    eₗ.symm.toLinearMap.mkContinuous 1 (by
      intro p
      change ‖eₗ.symm p‖ ≤ 1 * ‖p‖
      simpa only [eₗ, one_mul] using spatialH10GraphLinearEquiv_symm_norm_le n Ω p)
  have hf (p : spatialGraphClosedSubmodule n Ω) : f p = eₗ.symm p := by
    rfl
  have hsurj : Function.Surjective f := by
    intro u
    refine ⟨eₗ u, ?_⟩
    rw [hf]
    exact eₗ.symm_apply_apply u
  have hrange : DenseRange (fun φ : SpatialTestFunction n Ω => f (g φ)) :=
    hsurj.denseRange.comp hg f.continuous
  apply hrange.mono
  rintro u ⟨φ, rfl⟩
  refine ⟨φ, ?_⟩
  have he : eₗ (f (g φ)) = g φ := by
    rw [hf]
    exact eₗ.apply_symm_apply (g φ)
  have happ := spatialH10GraphLinearEquiv_apply n Ω (f (g φ))
  exact happ.symm.trans (congrArg Subtype.val he)

end SpaceTimeOptimality.Optimality.Provider
