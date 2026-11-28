module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseStep

/-! The actual accepted levels from the initial planar mesh. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality
/-- Reachability by completed physical phases, including the original mesh at level zero. -/
@[expose] def IsPlaneNVBPhysicalAcceptedLevel
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f)
    (adm : P.IsAdmissibleInternal Cg Cr) :
    P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr → Prop :=
  let Mesh := P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr
  let initial : Mesh := ⟨P,.refl,adm⟩
  let next := fun old new : Mesh =>
    Relation.ReflTransGen
      (IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf old)
      (.inl old) (.inr (.inr new))
  fun Q => Relation.ReflTransGen next initial Q

end SpaceTimeOptimality.Optimality
