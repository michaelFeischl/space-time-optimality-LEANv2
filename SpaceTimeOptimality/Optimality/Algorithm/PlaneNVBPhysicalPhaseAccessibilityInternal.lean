module

public import Mathlib.Order.WellFounded
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseStep

/-! Nested termination and accessibility of the reached coarsening states give accessibility of the entire phase. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem physical_phase_accessible_of_nested_and_coarsening_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let Mesh := P.ComparisonMeshInternal k Cg Cr
    let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
    let Search := Σ F : Mesh, Σ C : Catalog F, {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
    ∀ A : Mesh,
    let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
    (∀ M : ℕ → Mesh,M 0=A → ¬∀ n,phase (.inl (M n)) (.inl (M (n+1)))) →
    (∀ q : Search,Relation.ReflTransGen phase (.inl A) (.inr (.inl q)) →
      Acc (fun later earlier => phase earlier later) (.inr (.inl q))) →
    Acc (fun later earlier => phase earlier later) (.inl A) := by
  classical
  intro k Mesh Catalog Search A phase nested coarse
  by_contra missing
  obtain ⟨run,first,edges⟩ := not_acc_iff_exists_descending_chain.mp missing
  have reachable (n : ℕ) : Relation.ReflTransGen phase (.inl A) (run n) := by
    induction n with
    | zero => rw [first]
    | succ n ih => exact ih.tail (edges n)
  have notAcc (n : ℕ) : ¬Acc (fun later earlier => phase earlier later) (run n) :=
    not_acc_iff_exists_descending_chain.mpr ⟨fun i => run (n+i),by simp,fun i => edges (n+i)⟩
  have allNested (n : ℕ) : ∃ M : Mesh,run n=.inl M := by
    cases eq : run n with
    | inl M => exact ⟨M,rfl⟩
    | inr stage =>
      rcases stage with q | V
      · exact False.elim ((notAcc n) (eq ▸ coarse q (eq ▸ reachable n)))
      · have terminal : Acc (fun later earlier => phase earlier later) (.inr (.inr V)) := by
          constructor
          intro later event
          rcases later with _ | (_ | _) <;> exact False.elim event.choose_spec
        exact False.elim ((notAcc n) (eq ▸ terminal))
  choose M form using allNested
  apply nested M (Sum.inl.inj ((form 0).symm.trans first))
  intro n
  have e := edges n
  simpa only [form] using e

end SpaceTimeOptimality.Optimality
