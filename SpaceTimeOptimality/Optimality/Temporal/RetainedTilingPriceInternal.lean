module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingsInternal
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- The initial mismatch, local time scores, adjacent mismatch scores,
spatial leaf errors and the price of all stored local tree costs. -/
noncomputable def tilingPrice {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (initial localTime spatialError : (ℝ × ℝ) → NNReal)
    (interface : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (cost : (ℝ × ℝ) → ℕ)
    (β : NNReal) : NNReal :=
  let interval (i : Fin P.slabCount) := (P.cut i.castSucc, P.cut i.succ)
  initial (interval ⟨0, P.slabCount_pos⟩) +
    ∑ i : Fin P.slabCount, (localTime (interval i) +
      ((P.successor i).elim 0 fun j => interface (interval i) (interval j)) +
      spatialError (interval i) + β * cost (interval i))

/-- The temporal part of a price separates into its initial mismatch,
the sum of local scores and the sum of consecutive interface scores. -/
theorem tilingPrice_temporal_real_internal {T : {t : ℝ // 0<t}} (P : TimePartition T)
    (s l : (ℝ × ℝ) → NNReal) (j : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (β : NNReal) :
    let z := fun i : Fin P.slabCount => (P.cut i.castSucc,P.cut i.succ)
    (P.tilingPrice s l (fun _ => 0) j (fun _ => 0) β:ℝ)=
      (s (z ⟨0,P.slabCount_pos⟩):ℝ)+(∑ i,(l (z i):ℝ))+
      (∑ i, (((P.successor i).elim 0 (fun k => j (z i) (z k)) : NNReal) : ℝ)) := by
  intro z
  unfold tilingPrice
  simp only [Nat.cast_zero,mul_zero,add_zero,NNReal.coe_add,NNReal.coe_sum,Finset.sum_add_distrib,add_assoc]
  rfl

/-- A uniform bound on each local spatial error and storage cost gives the
corresponding total correction on the actual time partition. -/
theorem tilingPrice_spatial_error_le {T : {t : ℝ // 0<t}} (P : TimePartition T)
    (start time space : ℝ × ℝ → NNReal) (jump : (ℝ × ℝ) → (ℝ × ℝ) → NNReal)
    (cost : ℝ × ℝ → ℕ) (β K : NNReal)
    (hs : ∀ i : Fin P.slabCount, let z := (P.cut i.castSucc,P.cut i.succ); space z+β*cost z≤K) :
    P.tilingPrice start time space jump cost β ≤ P.tilingPrice start time (fun _ => 0) jump (fun _ => 0) β+P.slabCount*K := by
  unfold TimePartition.tilingPrice
  simp only [Nat.cast_zero,mul_zero,add_zero]
  have hconst : (∑ _ : Fin P.slabCount,K) = (P.slabCount : NNReal)*K := by simp
  rw [add_assoc,← hconst,← Finset.sum_add_distrib]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  rw [add_assoc]
  exact add_le_add le_rfl (hs i)

/-- If both endpoint mismatch contributions vanish along the path,
the purely temporal price is the sum of its local time scores. -/
theorem tilingPrice_temporal_eq_sum_internal {T : {t : ℝ // 0<t}} (P : TimePartition T)
    (start time : ℝ × ℝ → NNReal) (jump : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (β : NNReal) :
    let z := fun i : Fin P.slabCount => (P.cut i.castSucc,P.cut i.succ)
    start (z ⟨0,P.slabCount_pos⟩)=0 →
    (∀ i j, P.successor i=some j → jump (z i) (z j)=0) →
    P.tilingPrice start time (fun _ => 0) jump (fun _ => 0) β=∑ i,time (z i) := by
  intro z hstart hjump
  unfold tilingPrice
  dsimp only
  change start (z ⟨0,_⟩)+(∑ i, (time (z i)+(P.successor i).elim 0 (fun j => jump (z i) (z j))+0+β*(0:ℕ)))=_
  rw [hstart,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  cases he : P.successor i with
  | none => simp
  | some j => simp [hjump i j he]

/-- The total score decomposes into its temporal score and one priced
spatial contribution per actual slab. -/
theorem tilingPrice_eq_temporal_add_spatial_internal {T : {t : ℝ // 0<t}} (P : TimePartition T)
    (start time space : ℝ × ℝ → NNReal) (jump : (ℝ × ℝ) → (ℝ × ℝ) → NNReal)
    (cost : ℝ × ℝ → ℕ) (β : NNReal) :
    let z := fun i : Fin P.slabCount => (P.cut i.castSucc,P.cut i.succ)
    P.tilingPrice start time space jump cost β =
      P.tilingPrice start time (fun _ => 0) jump (fun _ => 0) β + ∑ i,(space (z i)+β*cost (z i)) := by
  intro z
  unfold tilingPrice
  simp only [z,Nat.cast_zero,mul_zero,add_zero,add_assoc,← Finset.sum_add_distrib]

/-- Each individual priced tree cost is bounded by the full path score. -/
theorem price_mul_cost_le_tilingPrice {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (initial localTime spatialError : (ℝ × ℝ) → NNReal)
    (interface : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (cost : (ℝ × ℝ) → ℕ)
    (β : NNReal) (i : Fin P.slabCount) :
    β * cost (P.cut i.castSucc, P.cut i.succ) ≤
      P.tilingPrice initial localTime spatialError interface cost β := by
  let interval (j : Fin P.slabCount) := (P.cut j.castSucc, P.cut j.succ)
  let term (j : Fin P.slabCount) := localTime (interval j) +
    ((P.successor j).elim 0 fun k => interface (interval j) (interval k)) +
    spatialError (interval j) + β * cost (interval j)
  calc
    _ ≤ term i := le_add_self
    _ ≤ ∑ j : Fin P.slabCount, term j :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
    _ ≤ _ := le_add_self

/-- The sum of the stored tree costs also passes the cap whenever the
accepted score is at most the squared target at price `τ²/B`. -/
theorem sum_cost_le_budget_of_tilingPrice_le {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd)
    (initial localTime spatialError : (ℝ × ℝ) → NNReal)
    (interface : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (cost : (ℝ × ℝ) → ℕ)
    (τ B : NNReal) (hτ : 0 < τ) (hB : 0 < B)
    (hprice : P.tilingPrice initial localTime spatialError interface cost (τ ^ 2 / B) ≤ τ ^ 2) :
    (∑ i : Fin P.slabCount, (cost (P.cut i.castSucc, P.cut i.succ) : NNReal)) ≤ B := by
  let β := τ ^ 2 / B
  let interval (i : Fin P.slabCount) := (P.cut i.castSucc, P.cut i.succ)
  let term (i : Fin P.slabCount) := localTime (interval i) +
    ((P.successor i).elim 0 fun j => interface (interval i) (interval j)) +
    spatialError (interval i) + β * cost (interval i)
  apply (mul_le_mul_iff_right₀ (div_pos (pow_pos hτ 2) hB)).mp
  calc
    _ = ∑ i : Fin P.slabCount, β * cost (interval i) := Finset.mul_sum ..
    _ ≤ ∑ i : Fin P.slabCount, term i := Finset.sum_le_sum fun _ _ => le_add_self
    _ ≤ P.tilingPrice initial localTime spatialError interface cost β := le_add_self
    _ ≤ τ ^ 2 := hprice
    _ = _ := (div_mul_cancel₀ _ hB.ne').symm

/-- On an empty retained catalog of feasible tilings the price is infinite.
Otherwise the extended infimum equals the score of some feasible tiling,
and every feasible tiling has price at least that score. -/
theorem retainedTilingPrice_minimum {tEnd : {t : ℝ // 0 < t}}
    (catalog : Finset (ℝ × ℝ)) (Cgrad : {c : ℝ // 1 ≤ c})
    (initial localTime spatialError : (ℝ × ℝ) → NNReal)
    (interface : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (cost : (ℝ × ℝ) → ℕ)
    (β : NNReal) :
    let paths := retainedTilings (tEnd := tEnd) catalog Cgrad
    let score := fun P : TimePartition tEnd =>
      P.tilingPrice initial localTime spatialError interface cost β
    let best := ⨅ P : paths, (score P.val : ENNReal)
    (paths = ∅ ∧ best = ⊤) ∨
      ∃ P ∈ paths, best = (score P : ENNReal) ∧ ∀ Q ∈ paths, score P ≤ score Q := by
  classical
  intro paths score best
  by_cases h : paths.Nonempty
  · obtain ⟨P, hP, hmin⟩ := Set.exists_min_image paths score
      (retainedTilings_finite catalog Cgrad) h
    refine Or.inr ⟨P, hP, le_antisymm (iInf_le _ (⟨P, hP⟩ : paths)) ?_, hmin⟩
    exact le_iInf fun Q => ENNReal.coe_le_coe.mpr (hmin Q.val Q.property)
  · have he : paths = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    letI : IsEmpty paths := ⟨fun Q => h ⟨Q.val, Q.property⟩⟩
    exact Or.inl ⟨he, iInf_of_empty _⟩

end SpaceTimeOptimality.Optimality.TimePartition
