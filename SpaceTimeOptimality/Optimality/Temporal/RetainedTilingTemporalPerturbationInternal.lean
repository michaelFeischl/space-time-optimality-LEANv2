module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingPriceInternal
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-! Sum spatial-energy perturbations on the original consecutive time
slabs. Each slab has at most one predecessor and one successor. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

variable {T : {t : ℝ // 0<t}} (P : TimePartition T)

theorem sum_successor_energy_le_internal (E : Fin P.slabCount → ℝ) (hE : ∀ i,0≤E i) :
    (∑ i : Fin P.slabCount, (P.successor i).elim 0 E)≤∑ i,E i := by
  let r := finRotate P.slabCount
  calc
    _ ≤ ∑ i,E (r i) := by
      apply Finset.sum_le_sum
      intro i _
      unfold successor
      split
      next hi =>
        have he : r i=⟨i.val+1,hi⟩ := by
          obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero P.slabCount_pos.ne'
          have step {m : ℕ} (j : Fin (m+1)) (hj : j.val+1<m+1) :
              finRotate (m+1) j=⟨j.val+1,hj⟩ := finRotate_of_lt (by omega)
          exact (show ∀ (j : Fin P.slabCount) (hj : j.val+1<P.slabCount),
            finRotate P.slabCount j=⟨j.val+1,hj⟩ from hn ▸ step) i hi
        simp [he]
      next => exact hE _
    _ = _ := Equiv.sum_comp r E

/-- Changing each local score and the moments at its endpoints changes
the total price by a constant times the sum of the local field errors. -/
theorem temporalPrice_perturbation_internal
    (su sv lu lv : (ℝ × ℝ) → NNReal) (ju jv : (ℝ × ℝ) → (ℝ × ℝ) → NNReal)
    (β : NNReal) (c : ℝ) (hc : 0≤c) (E : Fin P.slabCount → ℝ) (hE : ∀ i,0≤E i) :
    let z := fun i : Fin P.slabCount => (P.cut i.castSucc,P.cut i.succ)
    let i₀ : Fin P.slabCount := ⟨0,P.slabCount_pos⟩
    (su (z i₀):ℝ)≤2*(sv (z i₀):ℝ)+2*c*E i₀ →
    (∀ i,(lu (z i):ℝ)≤2*(lv (z i):ℝ)+2*E i) →
    (∀ i j,P.successor i=some j → (ju (z i) (z j):ℝ)≤3*(jv (z i) (z j):ℝ)+3*c*(E i+E j)) →
    (P.tilingPrice su lu (fun _ => 0) ju (fun _ => 0) β:ℝ) ≤
      3*(P.tilingPrice sv lv (fun _ => 0) jv (fun _ => 0) β:ℝ)+(2+8*c)*(∑ i,E i) := by
  intro z i₀ hs hl hj
  let J := fun (j : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (i : Fin P.slabCount) =>
    ((P.successor i).elim 0 fun l => j (z i) (z l) : NNReal)
  let next := fun i : Fin P.slabCount => (P.successor i).elim 0 E
  have hJ (i : Fin P.slabCount) : (J ju i:ℝ)≤3*(J jv i:ℝ)+3*c*(E i+next i) := by
    dsimp only [J,next]
    cases he : P.successor i with
    | none => simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) hc) (hE i)
    | some l => exact hj i l he
  have eqsum (s l : (ℝ × ℝ) → NNReal) (j : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) :
      (P.tilingPrice s l (fun _ => 0) j (fun _ => 0) β:ℝ)=
        (s (z i₀):ℝ)+(∑ i,(l (z i):ℝ))+(∑ i,(J j i:ℝ)) := by
    exact P.tilingPrice_temporal_real_internal s l j β
  have hsums := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hl i
  have hjumps := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hJ i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsums
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at hjumps
  have hn : (∑ i,next i)≤∑ i,E i := P.sum_successor_energy_le_internal E hE
  have h0 : E i₀≤∑ i,E i := Finset.single_le_sum (fun i _ => hE i) (Finset.mem_univ i₀)
  rw [eqsum,eqsum]
  linarith only [hs,hsums,hjumps,NNReal.coe_nonneg (sv (z i₀)),Finset.sum_nonneg (s:=Finset.univ) (fun i _ => NNReal.coe_nonneg (lv (z i))),
    mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0:ℝ)≤3) hc),
    mul_le_mul_of_nonneg_left h0 (mul_nonneg (by norm_num : (0:ℝ)≤2) hc)]

end SpaceTimeOptimality.Optimality.TimePartition
