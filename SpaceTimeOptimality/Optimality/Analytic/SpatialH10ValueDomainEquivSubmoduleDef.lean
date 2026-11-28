module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmodule
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- Explicit equivalence between the internal value-domain subtype and
the reviewed value submodule, using its propositional carrier equality. -/
noncomputable def spatialH10ValueDomainEquivSubmodule
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    SpatialH10ValueDomain n Ω ≃ spatialH10ValueSubmodule n Ω where
  toFun u := ⟨u.val, by
    change u.val ∈ (spatialH10ValueSubmodule n Ω : Set (SpatialL2 n Ω))
    rw [spatialH10ValueSubmodule_coe]
    exact u.property⟩
  invFun u := ⟨u.val, by
    have hu := u.property
    change u.val ∈ (spatialH10ValueSubmodule n Ω : Set (SpatialL2 n Ω)) at hu
    rw [spatialH10ValueSubmodule_coe] at hu
    exact hu⟩
  left_inv := by
    intro u
    apply Subtype.ext
    rfl
  right_inv := by
    intro u
    apply Subtype.ext
    rfl

end SpaceTimeOptimality.Optimality
