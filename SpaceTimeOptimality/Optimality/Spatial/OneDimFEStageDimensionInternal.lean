module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEFiniteSpan
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor
import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimOpenDomainBounded

/-! Finite dimensionality of the actual Sobolev-valued collocation stages.
The endpoint stage uses the common reduced spatial mesh. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimConformingFESpaceSubmodule_finiteDimensional
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    FiniteDimensional ℝ (oneDimConformingFESpaceSubmodule domain rootCount p M) := by
  let n : {d : ℕ // 0 < d} := ⟨1, Nat.zero_lt_succ 0⟩
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let L := spatialH10ValueLinear n domain.openDomain
  have hinj : Function.Injective L :=
    spatialH10ValueContinuousInternal_injective n domain.openDomain
  let S := oneDimConformingFESpaceSubmodule domain rootCount p M
  have himage : S.map L = oneDimConformingFESpaceL2Submodule domain rootCount p M := by
    apply SetLike.coe_injective
    rw [Submodule.map_coe, oneDimConformingFESpaceL2Submodule_coe]
    have hS : (S : Set _) = oneDimConformingFESpace domain rootCount p M :=
      oneDimConformingFESpaceSubmodule_coe domain rootCount p M
    rw [hS, oneDimConformingFESpaceL2]
    exact congrArg (fun g => g '' oneDimConformingFESpace domain rootCount p M)
      (funext (spatialH10ValueLinear_apply n domain.openDomain))
  letI : FiniteDimensional ℝ (S.map L) := by
    rw [himage]
    exact oneDimConformingFESpaceL2Submodule_finiteDimensional domain rootCount p M
  exact (Submodule.equivMapOfInjective L hinj S).symm.finiteDimensional

/-- The independent stage variables on a single physical slab form a
finite-dimensional real space for every permitted spatial mesh. -/
theorem oneDimRadau_stageSpace_finiteDimensional
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd) (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (i : Fin Q.time.slabCount) :
    FiniteDimensional ℝ ((l : Fin (j + 2)) →
      oneDimConformingFESpaceSubmodule domain rootCount p
        (if l = Fin.last (j + 1) then Q.reducedSpatial i else Q.spatial i)) := by
  letI (l : Fin (j + 2)) : FiniteDimensional ℝ
      (oneDimConformingFESpaceSubmodule domain rootCount p
        (if l = Fin.last (j + 1) then Q.reducedSpatial i else Q.spatial i)) :=
    oneDimConformingFESpaceSubmodule_finiteDimensional domain rootCount p _
  infer_instance

end SpaceTimeOptimality.Optimality
