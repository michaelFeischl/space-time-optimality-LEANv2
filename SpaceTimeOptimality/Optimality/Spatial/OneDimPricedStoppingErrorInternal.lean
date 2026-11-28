module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPhysicalPricedSearchInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Penalty accounting along the actual interval Binev search, including
steps whose blocking neighbor is split while the marked leaf remains. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}}
open Classical

local notation "Mesh" => OneDimForestMesh domain roots

private theorem split_sum (N : Mesh) (s : SpatialInterval) (w : SpatialInterval → NNReal) :
    ∑ T ∈ (N.splitMarkedCellsInternal {s}).cells.toFinset, w T =
      ∑ T ∈ N.cells.toFinset, if T=s then w (T.midpointChild false)+w (T.midpointChild true) else w T := by
  classical
  rw [List.sum_toFinset _ (N.splitMarkedCellsInternal {s}).cells_nodup,List.sum_toFinset _ N.cells_nodup,
    N.cells_splitMarkedCellsInternal]
  generalize N.cells = L
  induction L with
  | nil => simp
  | cons c cs ih =>
    simp only [Set.mem_singleton_iff] at ih
    by_cases he : c=s <;> simp [List.flatMap_cons,he,ih,add_assoc]

private theorem child_not_leaf (N : Mesh) (s : SpatialInterval) (hs : s∈N.cells) (side : Bool) :
    s.midpointChild side ∉ N.cells := by
  intro hc
  let c := s.midpointChild side
  have hn : s≠c := by
    intro he
    have hl := s.midpointChild_length side
    change c.right-c.left = _ at hl
    rw [← he] at hl
    linarith [s.left_lt_right]
  have hi := s.midpointChild_inside side
  have hx : (c.left+c.right)/2 ∈ Set.Ioo c.left c.right :=
    ⟨by linarith [c.left_lt_right],by linarith [c.left_lt_right]⟩
  exact N.cells_interior_disjoint s c hs hc hn _ ⟨lt_of_le_of_lt hi.1 hx.1,lt_of_lt_of_le hx.2 hi.2⟩ hx

private theorem penalty_step (N : Mesh) (w ν : SpatialInterval → NNReal) (m s : SpatialInterval)
    (hm : m∈N.cells) (hs : s∈N.cells) (hw : 0<w m)
    (hsub : w (s.midpointChild false)+w (s.midpointChild true)≤w s) :
    let v := oneDimBinevPenaltyAfterSplitInternal ν m s (w m)
    (∑ T ∈ (N.splitMarkedCellsInternal {s}).cells.toFinset, w T*v T) ≤
      (∑ T ∈ N.cells.toFinset, w T*ν T)+1 := by
  classical
  intro v
  rw [split_sum]
  have hin : m∈N.cells.toFinset := List.mem_toFinset.mpr hm
  have hone : (∑ T∈N.cells.toFinset, if T=m then (1:NNReal) else 0)=1 := by simp [hin]
  rw [← hone,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro T hT
  by_cases hTs : T=s
  · subst T
    have hchildren (side) : v (s.midpointChild side)=if s=m then ν m+(w m)⁻¹ else ν s := by
      cases side <;> simp [v,oneDimBinevPenaltyAfterSplitInternal]
    simp only [if_pos rfl,hchildren,← add_mul]
    by_cases hsm : s=m
    · subst s
      simp only [ite_true]
      exact (mul_le_mul_of_nonneg_right hsub (by positivity)).trans_eq (by simp [mul_add,hw.ne'])
    · simp [hsm,mul_le_mul_of_nonneg_right hsub (show 0≤ν s from zero_le)]
  · have hc (side : Bool) : T≠s.midpointChild side :=
      fun h => child_not_leaf N s hs side (h ▸ List.mem_toFinset.mp hT)
    by_cases hTm : T=m
    · subst T
      simp [v,oneDimBinevPenaltyAfterSplitInternal,hTs,hc,mul_add,hw.ne']
    · simp [v,oneDimBinevPenaltyAfterSplitInternal,hTs,hc,hTm]

/-- Each actual marked update increases the total of leaf weight times inherited
penalty by at most one. In an interval search exactly one physical leaf is added
per executed step. The count therefore includes repeated marks of the same leaf. -/
theorem OneDimForestMesh.PricedRunInternal.weightedPenalty_le_internal
    {w ν v : SpatialInterval → NNReal} {β : NNReal} {B : ℕ} {N M : Mesh}
    (h : PricedRunInternal w β B N ν (some (M,v)))
    (hsub : ∀ (A : Mesh) (s : SpatialInterval), s∈A.cells → w (s.midpointChild false)+w (s.midpointChild true)≤w s) :
    (∑ T∈M.cells.toFinset, w T*v T) + (N.cells.length : NNReal) ≤
      (∑ T∈N.cells.toFinset, w T*ν T) + (M.cells.length : NNReal) := by
  generalize ho : some (M,v) = out at h
  induction h with
  | discardInitial => cases ho
  | discardCap => cases ho
  | retain => cases ho; exact le_rfl
  | step N ν m s out _ _ hm hs _ _ _ _ ih =>
    have hnext := ih ho
    have hstep := penalty_step N w ν m s hm.1 hs (N.pricedMark_weight_pos_internal ν w β m hm) (hsub N s hs)
    rw [N.split_singleton_cells_length_internal s hs,Nat.cast_add,Nat.cast_one] at hnext
    dsimp only at hstep
    have hh := hnext.trans (add_le_add hstep (le_refl (M.cells.length : NNReal)))
    rw [← add_assoc,add_right_comm _ 1 (M.cells.length : NNReal)] at hh
    exact le_of_add_le_add_right hh

private theorem weight_le_price (w v β : NNReal) (hw : 0<w) (h : (v+w⁻¹)⁻¹ ≤ β) :
    w ≤ β*(1+w*v) := by
  have hd : 0<v+w⁻¹ := add_pos_of_nonneg_of_pos (by positivity) (inv_pos.mpr hw)
  have h1 : 1≤β*(v+w⁻¹) := (div_le_iff₀ hd).mp (by simpa only [one_div] using h)
  calc
    w = w*1 := (mul_one _).symm
    _ ≤ w*(β*(v+w⁻¹)) := mul_le_mul_of_nonneg_left h1 hw.le
    _ = β*(w*v+w*w⁻¹) := by ring
    _ = β*(1+w*v) := by rw [mul_inv_cancel₀ hw.ne',add_comm]

private theorem stopping_sum {α : Type*} (S : Finset α) (w v : α → NNReal) (β : NNReal)
    (hs : ∀ a∈S, w a≤β*(1+w a*v a))
    (hp : (∑ a∈S,w a*v a)≤(S.card : NNReal)) : ∑ a∈S,w a≤2*β*(S.card : NNReal) := by
  calc
    _ ≤ ∑ a∈S,β*(1+w a*v a) := Finset.sum_le_sum hs
    _ = β*((S.card : NNReal)+∑ a∈S,w a*v a) := by
      simp [Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_comm β (S.card : NNReal)]
    _ ≤ β*((S.card : NNReal)+S.card) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) β.coe_nonneg
    _ = _ := by ring

/-- At any retained physical stopping prefix with initial penalty zero,
the leaf error is at most twice the price times the number of final leaves. -/
theorem OneDimForestMesh.PricedRunInternal.stoppingError_le_internal
    {w v : SpatialInterval → NNReal} {β : NNReal} {B : ℕ} {N M : Mesh}
    (h : PricedRunInternal w β B N (fun _ => 0) (some (M,v)))
    (hsub : ∀ (A : Mesh) (s : SpatialInterval), s∈A.cells → w (s.midpointChild false)+w (s.midpointChild true)≤w s) :
    ∑ T∈M.cells.toFinset, w T ≤ 2*β*(M.cells.length : NNReal) := by
  classical
  have hpen := h.weightedPenalty_le_internal hsub
  simp only [mul_zero,Finset.sum_const_zero,zero_add] at hpen
  have hp := h.retained_properties_internal
  have hleaf (T : SpatialInterval) (hT : T∈M.cells.toFinset) :
      w T ≤ β*(1+w T*v T) := by
    by_cases hz : w T=0
    · simp [hz]
    have hprio := hp.2.2.2 T (List.mem_toFinset.mp hT)
    rw [oneDimBinevPriorityInternal,if_neg hz] at hprio
    exact weight_le_price _ _ _ (pos_iff_ne_zero.mpr hz) hprio
  have hn := List.toFinset_card_of_nodup M.cells_nodup
  have hpen' : (∑ T∈M.cells.toFinset,w T*v T) ≤ (M.cells.toFinset.card : NNReal) := by
    rw [hn]
    exact (le_add_of_nonneg_right (show 0≤(N.cells.length : NNReal) from zero_le)).trans hpen
  simpa only [hn] using stopping_sum M.cells.toFinset w v β hleaf hpen'

/-- One active mark spends exactly its price in the remaining weighted
penalty credit. The truncated subtraction also covers price zero. -/
theorem oneDimBinev_active_credit_internal (w ν β : NNReal) (hw : 0<w)
    (hp : β < (ν+w⁻¹)⁻¹) :
    w*(1-β*(ν+w⁻¹))+β=w*(1-β*ν) := by
  have hd : 0<ν+w⁻¹ := add_pos_of_nonneg_of_pos zero_le (inv_pos.mpr hw)
  have hfull : β*(ν+w⁻¹)<1 := (lt_div_iff₀ hd).mp (by simpa only [one_div] using hp)
  have hold : β*ν≤1 := (mul_le_mul_of_nonneg_left (le_self_add : ν≤ν+w⁻¹) zero_le).trans hfull.le
  apply NNReal.coe_injective
  push_cast [NNReal.coe_sub hfull.le,NNReal.coe_sub hold]
  field_simp [show (w:ℝ)≠0 by exact_mod_cast hw.ne']
  <;> ring

/-- A split spends at least β whenever the marked leaf has its full
weight in the comparison measure. A blocking split may occur elsewhere. -/
theorem OneDimForestMesh.pricedPatch_comparison_credit_internal (N : Mesh)
    (w a ν : SpatialInterval → NNReal) (β : NNReal) (m s : SpatialInterval)
    (hm : N.IsPricedMarkInternal ν w β m) (hs : s∈N.cells)
    (hsub : a (s.midpointChild false)+a (s.midpointChild true)≤a s)
    (charged : Prop) [Decidable charged] (hcharge : charged → a m=w m) :
    let v := oneDimBinevPenaltyAfterSplitInternal ν m s (w m)
    (∑ T∈(N.splitMarkedCellsInternal {s}).cells.toFinset,a T*(1-β*v T))+
      (if charged then β else 0) ≤ ∑ T∈N.cells.toFinset,a T*(1-β*ν T) := by
  classical
  intro v
  let debit := if charged then β else 0
  have hw := N.pricedMark_weight_pos_internal ν w β m hm
  have hact := hm.2.1
  rw [oneDimBinevPriorityInternal,if_neg hw.ne'] at hact
  let cre := fun x : NNReal => 1-β*x
  have hmark : a m*cre (ν m+(w m)⁻¹)+debit ≤ a m*cre (ν m) := by
    by_cases h : charged
    · simp only [debit,if_pos h,hcharge h]
      exact (oneDimBinev_active_credit_internal _ _ _ hw hact).le
    · simp only [debit,if_neg h,add_zero]
      exact mul_le_mul_of_nonneg_left (tsub_le_tsub_left (mul_le_mul_of_nonneg_left le_self_add zero_le) 1) zero_le
  have hone : (∑ T∈N.cells.toFinset,if T=m then debit else 0)=debit := by simp [List.mem_toFinset.mpr hm.1]
  change (∑ T∈(N.splitMarkedCellsInternal {s}).cells.toFinset,a T*cre (v T))+debit≤_
  rw [split_sum,← hone,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro T hT
  by_cases hTs : T=s
  · subst T
    have hc (b) : v (s.midpointChild b)=if s=m then ν m+(w m)⁻¹ else ν s := by
      cases b <;> simp [v,oneDimBinevPenaltyAfterSplitInternal]
    simp only [if_pos rfl,hc,← add_mul]
    by_cases hsm : s=m
    · subst s
      simp only [ite_true]
      exact (add_le_add (mul_le_mul_of_nonneg_right hsub zero_le) le_rfl).trans hmark
    · simp only [if_neg hsm,add_zero]
      exact mul_le_mul_of_nonneg_right hsub zero_le
  · have hc (side : Bool) : T≠s.midpointChild side :=
      fun he => child_not_leaf N s hs side (he ▸ List.mem_toFinset.mp hT)
    by_cases hTm : T=m
    · subst T
      simpa [v,oneDimBinevPenaltyAfterSplitInternal,hTs,hc] using hmark
    · simp [v,oneDimBinevPenaltyAfterSplitInternal,hTs,hTm,hc,cre]

end SpaceTimeOptimality.Optimality
