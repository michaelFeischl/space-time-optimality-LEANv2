module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPositiveMarkedRefinementInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal
public import Mathlib.Data.List.Chain

/-! Finite planar nested-loop executions with the actual measured stopping
test and prescribed bulk markings, including iteration-dependent ties. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  {T : {t : ℝ // 0 < t}}

local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- Geometry of one proper nested output for the specified mixed marks.
Admissibility of both meshes is carried by the comparison class in the run. -/
@[expose] def PlaneNVBSpaceTimeMeshV2.IsProperMarkedRealizationInternal (Q U : SpaceTime)
    (k : {n : ℕ // 2 ≤ n}) (Cg : {c : ℝ // 1 ≤ c}) (S : Finset Q.BulkTagInternal) : Prop :=
  let marks := Q.time.closedTimeMarksInternal k Cg (Finset.univ.filter fun i => Sum.inl i ∈ S)
  U ≠ Q ∧ Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q U ∧
  (∀ i ∈ marks, ∀ b : Fin (temporalSubdivisionCount k),
    ∃ q, U.time.slab q = Q.time.equalChildSlab i k b) ∧
  (∀ i ∉ marks, ∃ q, U.time.slab q = Q.time.slab i) ∧
  ∀ q, ∃ i, U.time.slab q ⊆ Q.time.slab i ∧
    ∀ z ∈ Q.markedSpatialRequestsInternal S i,
      PlaneNVBTree.isInternalAt ((U.spatial q).val.refinement z.root) z.path

private theorem measured_prefix {α : Type*} (η : α → ℝ) (target : ℝ)
    (move : ℕ → α → α → Prop)
    (N s : ℕ) (Q : α)
    (hstep : ∀ i, s ≤ i → i < s + N → ∀ Q, target < η Q → ∃ U, move i Q U) :
    ∃ tail : List α, tail.length ≤ N ∧
      (Q :: tail).IsChain (fun A B => target < η A ∧ ∃ i, move i A B) ∧
      (∀ i : Fin tail.length, move (s + i.val) ((Q :: tail)[i.val]) (tail[i.val])) ∧
      (tail.length = N ∨ η (tail.getLastD Q) ≤ target) := by
  induction N generalizing s Q with
  | zero => exact ⟨[], by simp, by simp, fun i => Fin.elim0 i, Or.inl rfl⟩
  | succ n ih =>
    by_cases active : target < η Q
    · obtain ⟨U, hu⟩ := hstep s (le_refl _) (by omega) Q active
      obtain ⟨tail, hlen, chain, indexed, last⟩ := ih (s + 1) U
        (fun i lo hi => hstep i (by omega) (by omega))
      refine ⟨U :: tail, by simpa using Nat.succ_le_succ hlen,
        List.isChain_cons_cons.mpr ⟨⟨active, s, hu⟩, chain⟩, ?_, ?_⟩
      · intro ⟨i, hi⟩
        cases i with
        | zero => simpa using hu
        | succ i =>
          have hi' : i < tail.length := Nat.lt_of_succ_lt_succ hi
          simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 i] using indexed ⟨i, hi'⟩
      · rcases last with hfill | hstop
        · exact Or.inl (by simp [hfill])
        · exact Or.inr (by simpa only [List.getLastD_cons] using hstop)
    · exact ⟨[], by simp, by simp, fun i => Fin.elim0 i, Or.inr (le_of_not_gt active)⟩

/-- For every prescribed legal marking, recomputation of the true Radau
estimators generates an actual admissible nested prefix. Its list ends at
the horizon or the target, and every edge realizes its own index's marks. -/
theorem planeNVB_exists_measuredNestedPrefix_internal
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (P : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {d : ℕ // 2 ≤ d})
    (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T P.time f)
    (θ : {v : ℝ // 0 < v ∧ v ≤ 1}) (rate : {v : ℝ // 0 < v ∧ v < 1})
    (start : P.ComparisonMeshInternal k Cg Cr) (N : ℕ) :
    let Mesh := P.ComparisonMeshInternal k Cg Cr
    let hxQ (Q : Mesh) := P.first_fe_of_reachable_internal k Q.property.1 p hx
    let hI (Q : Mesh) := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
    let η (Q : Mesh) := Q.val.measuredEstimatorInternal P.time (k.val - 2) (hI Q) p x (hxQ Q) f hf
    let localSq (Q : Mesh) := Q.val.measuredLocalSqInternal P.time (k.val - 2) (hI Q) p x (hxQ Q) f hf
    ∀ mark : ℕ → (Q : Mesh) → Finset Q.val.BulkTagInternal,
      (∀ i < N, ∀ Q, rate.val * η start < η Q →
        Q.val.IsBulkMarkingInternal (fun t => (localSq Q t).val) θ.val (mark i Q)) →
      let move (i : ℕ) (Q U : Mesh) :=
        Q.val.IsBulkMarkingInternal (fun t => (localSq Q t).val) θ.val (mark i Q) ∧
        Q.val.IsProperMarkedRealizationInternal U.val k Cg (mark i Q)
      ∃ tail : List Mesh, tail.length ≤ N ∧
        (start :: tail).IsChain (fun Q U => rate.val * η start < η Q ∧ ∃ i, move i Q U) ∧
        (∀ i : Fin tail.length, move i.val ((start :: tail)[i.val]) (tail[i.val])) ∧
        (tail.length = N ∨ η (tail.getLastD start) ≤ rate.val * η start) := by
  intro Mesh hxQ hI η localSq mark hmark move
  let target := rate.val * η start
  have htarget : 0 ≤ target := mul_nonneg rate.property.1.le (Real.sqrt_nonneg _)
  have step (i : ℕ) (_lo : 0 ≤ i) (hi : i < 0 + N) (Q : Mesh) (active : target < η Q) : ∃ U, move i Q U := by
    have pos := htarget.trans_lt active
    have bulk := hmark i (by simpa only [Nat.zero_add] using hi) Q active
    let k' : {d : ℕ // 2 ≤ d} := ⟨k.val - 2 + 2, Nat.le_add_left 2 _⟩
    have hk : k' = k := Subtype.ext (Nat.sub_add_cancel k.property)
    have out := Q.val.positiveMeasured_markedRefinement_internal P.time (k.val - 2) (hI Q)
      p x (hxQ Q) f hf Cg Cr Q.property.2.1 θ.val θ.property.1 pos (mark i Q) bulk
    obtain ⟨U, proper, reach, adm, children, unmarked, spaces⟩ := out
    have real' : Q.val.IsProperMarkedRealizationInternal U k' Cg (mark i Q) :=
      ⟨proper, reach, children, unmarked, spaces⟩
    have real := (congrArg (fun d => Q.val.IsProperMarkedRealizationInternal U d Cg (mark i Q)) hk).mp real'
    exact ⟨⟨U, Q.property.1.trans real.2.1, adm⟩, bulk, real⟩
  simpa only [Nat.zero_add] using measured_prefix η target move N 0 start step

end SpaceTimeOptimality.Optimality
