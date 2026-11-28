module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimPhysicalPricedStoppingInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPricedCompetitorBoundInternal

/-! Both fixed-price comparisons and retention at a comparator-affordable
cap for every actual local search under the finite physical weights. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
local notation "Mesh" => OneDimForestMesh domain roots

/-- A discarded prefix can be continued at any strictly larger cap with
the same already-executed marks. Every retained extension has more leaves
than the original cap. -/
theorem OneDimForestMesh.PricedRunInternal.extend_discarded_internal
    {w ν : SpatialInterval → NNReal} {β : NNReal} {B B' : ℕ} (hB : B<B') {N : Mesh}
    (h : PricedRunInternal w β B N ν none) (hg : N.IsTwoToOneGraded) :
    ∃ out, PricedRunInternal w β B' N ν out ∧
      ∀ M v, out=some (M,v) → B<M.cells.length := by
  generalize he : (none : Option (Mesh × (SpatialInterval → NNReal)))=o at h
  induction h with
  | discardInitial N ν hsmall =>
    obtain ⟨o,h⟩ := N.exists_pricedRunInternal hg ν w β B'
    refine ⟨o,h,?_⟩
    intro M v ho
    subst o
    exact hsmall.trans_le (cells_length_le_of_refines h.retained_properties_internal.1)
  | retain => cases he
  | discardCap N ν hcap hactive =>
    obtain ⟨m,hm⟩ := N.exists_pricedMarkInternal ν w β hactive
    obtain ⟨s,hs,hchain,hg',hneed⟩ := N.exists_executable_necessary_singletonPatch_internal m hg hm.1
    let U := N.splitMarkedCellsInternal {s}
    obtain ⟨o,hr⟩ := U.exists_pricedRunInternal hg' (oneDimBinevPenaltyAfterSplitInternal ν m s (w m)) w β B'
    refine ⟨o,.step N ν m s o (hcap ▸ hB) hg hm hs hchain hg' hneed hr,?_⟩
    intro M v ho
    subst o
    have hlen := cells_length_le_of_refines hr.retained_properties_internal.1
    have hu : U.cells.length=N.cells.length+1 := N.split_singleton_cells_length_internal s hs
    omega
  | step N ν m s o hb hg hm hs hchain hg' hn _ ih =>
    obtain ⟨out,hr,hmore⟩ := ih hg' he
    exact ⟨out,.step N ν m s out (hb.trans hB) hg hm hs hchain hg' hn hr,hmore⟩

/-- Once a graded comparison tree costs at most βB, every tie choice
retains a physical stopping prefix and satisfies both price comparisons.
The comparison uses genuine truncated gradient and forcing errors. -/
theorem oneDimPhysicalPricedSearch_of_affordable_comparator_internal
    (F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (N S : Mesh) (hg : N.IsTwoToOneGraded) (hs : S.IsTwoToOneGraded) (href : N.Refines S)
    (I : ℝ × ℝ) (β : NNReal) (hβ : 0<β) (B : ℕ) (out) :
    let e := oneDimPhysicalSearchWeightInternal F p k u f
    let w := oneDimFiniteSearchWeightInternal F I e
    let E := oneDimFiniteSearchLeafSumInternal F I e
    E S+β*S.cells.length≤β*B →
    N.PricedRunInternal w β B (fun _ => 0) out →
    ∃ M v, out=some (M,v) ∧ β*M.cells.length≤E S+β*S.cells.length ∧
      E M+β*M.cells.length≤3*(E S+β*S.cells.length) := by
  intro e w E hbudget hrun
  have hsub := oneDimFinitePhysicalSearchWeight_midpoint_le_internal F p k u f I
  cases out with
  | some pair =>
    obtain ⟨M,v⟩ := pair
    exact ⟨M,v,rfl,hrun.cost_le_comparator_internal S href hs hsub,hrun.price_le_three_comparator_internal S href hs hsub⟩
  | none =>
    obtain ⟨B₀,hcap⟩ := oneDimFiniteSearch_eventualBoundedResult_internal F N hg
    let B' := max (B+1) B₀
    have hmore : B<B' := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
    obtain ⟨o,hr,hl⟩ := hrun.extend_discarded_internal hmore hg
    obtain ⟨M,v,ho,_⟩ := hcap B' (le_max_right ..) I e β (fun _ => 0) o hr
    subst o
    have hc := hr.cost_le_comparator_internal S href hs hsub
    have hlt : β*B<β*(M.cells.length:NNReal) := mul_lt_mul_of_pos_left (by exact_mod_cast hl M v rfl) hβ
    exact (hlt.not_ge (hc.trans hbudget)).elim

end SpaceTimeOptimality.Optimality
