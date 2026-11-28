module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingsInternal
public import Mathlib.Data.Finset.Sort

/-! Construct a genuine strictly ordered partition from finite physical cuts.
This is used to insert equal-section children or prune them back to a parent. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- Every finite set of admissible physical cuts containing both endpoints
determines a unique positive time partition with exactly those cuts. -/
theorem existsUnique_of_cutFinset_internal
    (tEnd : {t : ℝ // 0 < t}) (C : Finset ℝ) (h0 : 0 ∈ C) (hT : tEnd.val ∈ C)
    (hbound : ∀ t ∈ C, t ∈ Icc 0 tEnd.val) :
    ∃! P : TimePartition tEnd, (List.ofFn P.cut).toFinset = C := by
  classical
  have hcard : 1 < C.card := Finset.one_lt_card.mpr ⟨0,h0,tEnd.val,hT,tEnd.property.ne⟩
  let n := C.card - 1
  have hn : 0 < n := by dsimp [n]; omega
  let e : Fin (n+1) ≃o C := C.orderIsoOfFin (by dsimp [n]; omega)
  let f : Fin (n+1) → ℝ := fun i => (e i).val
  have hmono : StrictMono f := fun _ _ h => e.strictMono h
  have hrange (x : ℝ) : (∃ i, f i = x) ↔ x ∈ C := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  obtain ⟨z,hz⟩ := (hrange 0).2 h0
  obtain ⟨t,ht⟩ := (hrange tEnd.val).2 hT
  have hz0 : f 0 = 0 := le_antisymm (hz ▸ hmono.monotone (Fin.zero_le z)) (hbound _ (e 0).property).1
  have htn : f (Fin.last n) = tEnd.val :=
    le_antisymm (hbound _ (e (Fin.last n)).property).2 (ht ▸ hmono.monotone (Fin.le_last t))
  let P : TimePartition tEnd := ⟨n, hn, f, hmono, hz0, htn⟩
  have hP : (List.ofFn P.cut).toFinset = C := by
    ext x
    simpa only [List.mem_toFinset, List.mem_ofFn, Set.mem_range, P] using hrange x
  exact ⟨P,hP,fun Q hQ => cutFinset_injective_internal (hQ.trans hP.symm)⟩

end SpaceTimeOptimality.Optimality.TimePartition
