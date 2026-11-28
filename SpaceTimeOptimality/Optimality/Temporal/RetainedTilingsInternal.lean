module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilings

public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
public import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort

/-! The feasible paths in the finite retained-interval catalog are genuine
time partitions with the one-sided grading condition from the algorithm. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- Strictly ordered time partitions are determined by their finite physical cut set. -/
theorem cutFinset_injective_internal {tEnd : {t : ℝ // 0 < t}} :
    Function.Injective (fun P : TimePartition tEnd => (List.ofFn P.cut).toFinset) := by
  intro P Q heq
  have hs (R : TimePartition tEnd) : (List.ofFn R.cut).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr R.cut_strictMono
  have hlist := (hs P).eq_of_mem_iff (hs Q) fun x => by
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp heq x
  cases P with
  | mk n hn f hmono hzero hlast =>
    cases Q with
    | mk m hm g gmono gzero glast =>
      change List.ofFn f = List.ofFn g at hlist
      have hlength := congrArg List.length hlist
      simp only [List.length_ofFn, Nat.add_right_cancel_iff] at hlength
      subst m
      obtain rfl := List.ofFn_injective hlist
      rfl

/-- A finite catalog admits only finitely many full time tilings, even when
different choices can tie in the price search. -/
theorem retainedTilings_finite {tEnd : {t : ℝ // 0 < t}}
    (catalog : Finset (ℝ × ℝ)) (Cgrad : {c : ℝ // 1 ≤ c}) :
    (retainedTilings (tEnd := tEnd) catalog Cgrad).Finite := by
  classical
  let cuts (P : TimePartition tEnd) := (List.ofFn P.cut).toFinset
  apply Set.Finite.of_finite_image (f := cuts) _ cutFinset_injective_internal.injOn
  apply ((insert 0 (catalog.image Prod.snd)).powerset.finite_toSet).subset
  rintro s ⟨P, hP, rfl⟩
  apply Finset.mem_powerset.mpr
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Finset.mem_insert.mpr (Or.inl P.cut_zero)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(P.cut j.castSucc, P.cut j.succ), hP.2 j, rfl⟩)

/-- For any finite price on the feasible full tilings, the minimum is attained
when a tiling exists. This retains every minimizer permitted by the algorithm. -/
theorem exists_minimizing_retainedTiling {tEnd : {t : ℝ // 0 < t}}
    (catalog : Finset (ℝ × ℝ)) (Cgrad : {c : ℝ // 1 ≤ c})
    (score : TimePartition tEnd → ℝ)
    (h : (retainedTilings (tEnd := tEnd) catalog Cgrad).Nonempty) :
    ∃ P ∈ retainedTilings catalog Cgrad, ∀ Q ∈ retainedTilings catalog Cgrad,
      score P ≤ score Q :=
  Set.exists_min_image _ score (retainedTilings_finite catalog Cgrad) h

end SpaceTimeOptimality.Optimality.TimePartition
