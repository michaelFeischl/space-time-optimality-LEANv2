module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelNestedStepInternal
public import Mathlib.Data.List.Chain

/-! Finite executions of the interval nested loop with recomputed indicators
and arbitrary legal marking choices, up to its measured stopping test. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain roots tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd Q₀ load)

/-- For any legal marking rule and any finite horizon, one obtains a prefix
of actual successful nested geometric transitions. Every transition starts
above the stopping threshold and uses its own recomputed Radau estimator.
The prefix either fills its horizon or reaches the measured target. -/
theorem oneDimModel_exists_measured_nestedPrefix_internal
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (rate : {r : ℝ // 0 < r ∧ r < 1})
    (start : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀)
    (N : ℕ) :
    let Mesh := OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀
    let η := fun Q : Mesh => oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
    let ηloc := fun Q : Mesh => oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
    ∀ (mark : (Q : Mesh) → Finset Q.val.BulkTag),
      (∀ Q, 0 < η Q → Q.val.IsBulkMarking (fun i => (ηloc Q (.inl i)).val) (fun x => (ηloc Q (.inr x)).val)
        θ.val (mark Q)) →
      ∃ tail : List Mesh, tail.length ≤ N ∧
        (start :: tail).IsChain (fun Q U =>
          rate.val * η start < η Q ∧ Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL
            (mark Q).toLeft (mark Q).toRight U.val ∧ Q.val.Reachable k U.val ∧ U ≠ Q) ∧
        (tail.length = N ∨ η (tail.getLastD start) ≤ rate.val * η start) := by
  intro Mesh η ηloc mark hmark
  let target := rate.val * η start
  have h0 : 0 ≤ target := mul_nonneg rate.property.1.le (Real.sqrt_nonneg _)
  let step := fun (Q U : Mesh) => target < η Q ∧
    Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL (mark Q).toLeft (mark Q).toRight U.val ∧
    Q.val.Reachable k U.val ∧ U ≠ Q
  have hnext (Q : Mesh) (h : target < η Q) : ∃ U, step Q U := by
    have hpos := h0.trans_lt h
    obtain ⟨U,hU,_⟩ := oneDimModel_existsUnique_proper_nestedStep_internal domain roots tEnd p k Cgrad CrCFL
      Q₀ hQ₀ Q load u₀ hload θ (mark Q) hpos (hmark Q hpos)
    exact ⟨U,h,hU⟩
  have hprefix (n : ℕ) : ∀ Q : Mesh, ∃ tail : List Mesh, tail.length ≤ n ∧
      (Q :: tail).IsChain step ∧ (tail.length = n ∨ η (tail.getLastD Q) ≤ target) := by
    induction n with
    | zero => intro Q; exact ⟨[],by simp,by simp,Or.inl rfl⟩
    | succ n ih =>
      intro Q
      by_cases h : target < η Q
      · obtain ⟨U,hu⟩ := hnext Q h
        obtain ⟨tail,hlen,hchain,hstop⟩ := ih U
        refine ⟨U::tail,by simpa using Nat.succ_le_succ hlen,List.isChain_cons_cons.mpr ⟨hu,hchain⟩,?_⟩
        rcases hstop with hfill|hthreshold
        · exact Or.inl (by simp [hfill])
        · exact Or.inr (by simpa only [List.getLastD_cons] using hthreshold)
      · exact ⟨[],by simp,by simp,Or.inr (le_of_not_gt h)⟩
  exact hprefix N start

end SpaceTimeOptimality.Optimality
