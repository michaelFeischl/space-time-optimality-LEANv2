module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPricedComparisonMassInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPricedStoppingErrorInternal

/-! The fixed-price Binev comparison for the actual one-dimensional
necessary-patch search, for every choice of a maximizing mark. -/

public section

open Classical

namespace SpaceTimeOptimality.Optimality.OneDimForestMesh

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
local notation "Mesh" => OneDimForestMesh domain roots

private theorem step_count (N S : Mesh) (s : SpatialInterval) (hs : s∈N.cells) :
    let U := N.splitMarkedCellsInternal {s}
    (U.internalCells\S.internalCells).card=(N.internalCells\S.internalCells).card+
      (if s∈S.internalCells then 0 else 1) := by
  classical
  intro U
  change ((N.splitMarkedCellsInternal {s}).internalCells\S.internalCells).card=_
  rw [N.internalCells_split_singleton_internal s hs]
  by_cases h : s∈S.internalCells
  · have he : insert s N.internalCells\S.internalCells=N.internalCells\S.internalCells := by
      ext t
      by_cases ht : t=s <;> simp [ht,h]
    rw [he,if_pos h,Nat.add_zero]
  · have he : insert s N.internalCells\S.internalCells=insert s (N.internalCells\S.internalCells) := by
      ext t
      by_cases ht : t=s <;> simp [ht,h]
    rw [he,Finset.card_insert_of_notMem (fun h => N.not_internalCell_of_mem_cells s hs (Finset.mem_sdiff.mp h).1),if_neg h]

private theorem credit_count {w ν v : SpatialInterval → NNReal} {β : NNReal} {B : ℕ} {N M : Mesh}
    (h : PricedRunInternal w β B N ν (some (M,v))) (S : Mesh) (hS : S.IsTwoToOneGraded)
    (hsub : ∀ (A : Mesh) (s : SpatialInterval), s∈A.cells → w (s.midpointChild false)+w (s.midpointChild true)≤w s) :
    let a := S.pricedComparisonMassInternal w
    let P := fun (A : Mesh) (u : SpatialInterval → NNReal) => ∑ t∈A.cells.toFinset,a t*(1-β*u t)
    P M v+β*(M.internalCells\S.internalCells).card ≤ P N ν+β*(N.internalCells\S.internalCells).card := by
  intro a P
  generalize ho : some (M,v)=out at h
  induction h with
  | discardInitial => cases ho
  | discardCap => cases ho
  | retain => cases ho; exact le_rfl
  | step N ν m s out _ hg hm hs _ _ hn _ ih =>
    have inc := step_count N S s hs
    let U := N.splitMarkedCellsInternal {s}
    let u := oneDimBinevPenaltyAfterSplitInternal ν m s (w m)
    have hc : s∉S.internalCells → a m=w m := fun h =>
      S.pricedComparisonMass_outside_internal w m (fun hi => h (N.pricedPatch_inside_of_mark_internal S m s hg hS hs hn hi))
    have hpay : P U u+(if s∉S.internalCells then β else 0) ≤ P N ν :=
      N.pricedPatch_comparison_credit_internal w a ν β m s hm hs (S.pricedComparisonMass_midpoint_internal N w s hs (hsub N s hs)) _ hc
    have hnext := ih ho
    apply hnext.trans
    change P U u+β*(↑((U.internalCells\S.internalCells).card):NNReal)≤_
    rw [inc,Nat.cast_add,mul_add]
    by_cases hsi : s∈S.internalCells
    · simpa [hsi] using add_le_add hpay (le_refl (β*(↑((N.internalCells\S.internalCells).card):NNReal)))
    · simp only [if_neg hsi,Nat.cast_one,mul_one]
      rw [add_comm (β*_) β]
      simpa [hsi,add_assoc] using add_le_add hpay (le_refl (β*(↑((N.internalCells\S.internalCells).card):NNReal)))

/-- The first fixed-price comparison of the manuscript, rearranged to
avoid subtracting leaf counts. This counts every physical patch, including
steps where a blocking neighbor is bisected and the mark is repeated. -/
theorem PricedRunInternal.cost_le_comparator_internal
    {w v : SpatialInterval → NNReal} {β : NNReal} {B : ℕ} {N M : Mesh}
    (h : PricedRunInternal w β B N (fun _ => 0) (some (M,v))) (S : Mesh)
    (href : N.Refines S) (hS : S.IsTwoToOneGraded)
    (hsub : ∀ (A : Mesh) (s : SpatialInterval), s∈A.cells → w (s.midpointChild false)+w (s.midpointChild true)≤w s) :
    β*(M.cells.length : NNReal)≤(∑ t∈S.cells.toFinset,w t)+β*S.cells.length := by
  have hc := credit_count h S hS hsub
  dsimp only at hc
  have he : N.internalCells\S.internalCells=∅ := Finset.sdiff_eq_empty_iff_subset.mpr (internalCells_mono_of_refines_internal href)
  simp only [mul_zero,tsub_zero,mul_one,he,Finset.card_empty,Nat.cast_zero,add_zero] at hc
  have hdiff : β*↑((M.internalCells\S.internalCells).card)≤∑ t∈S.cells.toFinset,w t :=
    (le_add_self.trans hc).trans (pricedComparisonMass_initial_le_internal href w)
  have hM := M.internalCells_card_add_roots_eq_cells_length
  have hSnum := S.internalCells_card_add_roots_eq_cells_length
  have had : M.internalCells.card≤(M.internalCells\S.internalCells).card+S.internalCells.card := Finset.card_le_card_sdiff_add_card
  have hlen : M.cells.length ≤ (M.internalCells\S.internalCells).card+S.cells.length := by omega
  calc
    _ ≤ β*((↑((M.internalCells\S.internalCells).card):NNReal)+S.cells.length) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) zero_le
    _ = _ := mul_add ..
    _ ≤ _ := add_le_add hdiff le_rfl

/-- In one dimension W is exactly the number of leaves and Λ=1. -/
theorem PricedRunInternal.price_le_three_comparator_internal
    {w v : SpatialInterval → NNReal} {β : NNReal} {B : ℕ} {N M : Mesh}
    (h : PricedRunInternal w β B N (fun _ => 0) (some (M,v))) (S : Mesh)
    (href : N.Refines S) (hS : S.IsTwoToOneGraded)
    (hsub : ∀ (A : Mesh) (s : SpatialInterval), s∈A.cells → w (s.midpointChild false)+w (s.midpointChild true)≤w s) :
    (∑ t∈M.cells.toFinset,w t)+β*M.cells.length ≤ 3*((∑ t∈S.cells.toFinset,w t)+β*S.cells.length) := by
  calc
    _ ≤ 2*β*(M.cells.length : NNReal)+β*M.cells.length := add_le_add (h.stoppingError_le_internal hsub) le_rfl
    _ = 3*(β*M.cells.length) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.cost_le_comparator_internal S href hS hsub) zero_le

end SpaceTimeOptimality.Optimality.OneDimForestMesh
