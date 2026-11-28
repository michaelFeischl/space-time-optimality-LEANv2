module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredNestedPrefixInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedNestedReductionWindowInternal

/-! A legal finite planar nested prefix ends below its prescribed target
once it is allowed the uniform reduction horizon. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Read the list in order, repeating its own last value after the actual
edges. Every index then refers to a genuine member of the supplied list. -/
private theorem index_finite_chain {α : Type*} (R : α → α → Prop) (start : α)
    (tail : List α) (chain : (start :: tail).IsChain R) :
    ∃ M : ℕ → α, M 0 = start ∧ M tail.length = tail.getLastD start ∧
      (∀ i, M i ∈ start :: tail) ∧ (∀ i < tail.length, R (M i) (M (i+1))) := by
  induction tail generalizing start with
  | nil =>
    exact ⟨fun _ => start, rfl, rfl, fun _ => List.mem_cons_self, by simp⟩
  | cons v t ih =>
    obtain ⟨first, rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨U, hhead, hlast, hmem, hedges⟩ := ih v rest
    let M : ℕ → α
      | 0 => start
      | i+1 => U i
    refine ⟨M, rfl, ?_, ?_, ?_⟩
    · exact hlast.trans (List.getLastD_cons.symm)
    · intro i
      cases i with
      | zero => exact List.mem_cons_self
      | succ i => exact List.mem_cons_of_mem start (hmem i)
    · intro i hi
      cases i with
      | zero => simpa only [M, hhead] using first
      | succ i => exact hedges i (Nat.lt_of_succ_lt_succ hi)

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- One horizon works for all actual admissible lists, data, permitted
markings and spatial completions. Analytic bounds are used only on meshes
in the list, with reliability at its start and quasi-best at its last mesh. -/
theorem planeNVBCitedNestedPrefix_termination_internal
    (p : {d : ℕ // 1 ≤ d}) (k : {d : ℕ // 2 ≤ d})
    (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}) (γ R K : {c : ℝ // 0 < c})
    (cited : PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a (k.val-2) p Cr)
    (θ : {v : ℝ // 0 < v ∧ v ≤ 1}) (rate : {v : ℝ // 0 < v ∧ v < 1}) :
    ∃ L : ℕ, 0 < L ∧ ∀ (P : SpaceTime) (x : SpatialH10 n₂ Ω)
      (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
      (start : P.ComparisonMeshInternal k Cg Cr) (tail : List (P.ComparisonMeshInternal k Cg Cr)),
      let hxQ (Q : P.ComparisonMeshInternal k Cg Cr) := P.first_fe_of_reachable_internal k Q.property.1 p hx
      let hI (Q : P.ComparisonMeshInternal k Cg Cr) := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
      let η (Q : P.ComparisonMeshInternal k Cg Cr) :=
        Q.val.measuredEstimatorInternal P.time (k.val-2) (hI Q) p x (hxQ Q) f hf
      let localSq (Q : P.ComparisonMeshInternal k Cg Cr) :=
        Q.val.measuredLocalSqInternal P.time (k.val-2) (hI Q) p x (hxQ Q) f hf
      let last := tail.getLastD start
      0 < η start → tail.length ≤ L →
      (start :: tail).IsChain (fun Q U => rate.val * η start < η Q ∧
        ∃ S : Finset Q.val.BulkTagInternal,
          Q.val.IsBulkMarkingInternal (fun t => (localSq Q t).val) θ.val S ∧
          Q.val.IsProperMarkedRealizationInternal U.val k Cg S) →
      (tail.length = L ∨ η last ≤ rate.val * η start) →
      (∀ Q ∈ start :: tail, PlaneNVBAugmentedRadauInfSupInternal Q.val p k γ.val) →
      PlaneNVBCitedReliabilityAtInternal P p k Cg Cr R start x (hxQ start) f hf →
      PlaneNVBCitedQuasiBestAtInternal P p k Cg Cr K last x (hxQ last) f →
      η last ≤ rate.val * η start := by
  obtain ⟨L, hL, window⟩ := planeNVBCitedNestedReduction_window_internal
    (a₀ := a) (T := T) p k Cg Cr γ R K cited θ rate
  refine ⟨L, hL, ?_⟩
  intro P x hx f hf start tail hxQ hI η localSq last hpos hlen chain doneRule stab rel best
  by_cases short : tail.length < L
  · exact doneRule.resolve_left (Nat.ne_of_lt short)
  have full : tail.length = L := Nat.le_antisymm hlen (Nat.le_of_not_gt short)
  obtain ⟨M, hhead, hlast, hmem, hedges⟩ := index_finite_chain _ start tail chain
  have endEq : M L = last := full ▸ hlast
  have success : ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ η (M i) ≤ rate.val * η (M 0) := by
    apply window P x hx f hf M
    · simpa only [hhead] using hpos
    · intro i hi _
      obtain ⟨S, hbulk, geom⟩ := (hedges i (hi.trans_eq full.symm)).2
      exact ⟨S, hbulk, geom.2.1, geom.2.2.1, geom.2.2.2.2⟩
    · exact fun i _ => stab (M i) (hmem i)
    · simpa only [hhead] using rel
    · simpa only [endEq] using best
  obtain ⟨i, _, hi, hsuccess⟩ := success
  have bound : η (M i) ≤ rate.val * η start := by simpa only [hhead] using hsuccess
  by_cases interior : i < L
  · exact ((hedges i (interior.trans_eq full.symm)).1.not_ge bound).elim
  · have atEnd : i = L := Nat.le_antisymm hi (Nat.le_of_not_gt interior)
    simpa only [atEnd, endEq] using bound

end SpaceTimeOptimality.Optimality
