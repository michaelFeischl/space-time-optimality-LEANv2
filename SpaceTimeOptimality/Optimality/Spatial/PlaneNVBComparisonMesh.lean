module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeRefinementStep
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeAdmissible

/-! Literal refinement/catalog source owner: ComparisonMesh. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "S" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- All final-admissible descendants of the actual initial planar mesh. -/
def ComparisonMeshInternal (k : {q : ℕ // 2≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (P : Mesh) : Type :=
  {Q : Mesh // Relation.ReflTransGen (RefinementStepInternal k) P Q ∧ Q.IsAdmissibleInternal Cg Cr}

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
