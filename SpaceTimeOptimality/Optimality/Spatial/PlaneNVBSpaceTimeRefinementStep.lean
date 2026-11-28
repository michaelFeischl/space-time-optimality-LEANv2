module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionStep
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import SpaceTimeOptimality.Optimality.Semantics.EqualChildSlab
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic

/-! Literal refinement/catalog source owner: RefinementStep. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "S" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- One planar spatial patch on one time slab, or one equal time section
with an independently refinable inherited conforming forest on each child.
The comparison class only tests admissibility of the final mesh. -/
inductive RefinementStepInternal (k : {q : ℕ // 2≤q}) : Mesh → Mesh → Prop
  | space (I : TimePartition T) (M : Fin I.slabCount → S) (i : Fin I.slabCount) (N : S)
      (patch : PlaneNVBMeshV2.FixedPatchStep (M i) N) :
      RefinementStepInternal k ⟨I,M⟩ ⟨I,Function.update M i N⟩
  | time (P Q : Mesh) (step : P.time.IsEqualMSectionStep Q.time k)
      (i : Fin P.time.slabCount)
      (cuts : range Q.time.cut=range P.time.cut ∪ range (P.time.equalChildCut i k))
      (inheritance : ∀ q,∃ b, Q.time.slab q ⊆ P.time.slab b ∧
        (b=i → ∃ j,Q.time.slab q=P.time.equalChildSlab i k j ∧
          Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial b) (Q.spatial q)) ∧
        (b≠i → Q.time.slab q=P.time.slab b ∧ Q.spatial q=P.spatial b)) :
      RefinementStepInternal k P Q

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
