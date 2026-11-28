module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralAffineCorrectionInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength

/-! Simultaneous affine endpoint corrections on the actual long slabs of a
physical partition. The endpoint amplitudes and their total cost are derived
from the original scalar polynomial traces. This is only the long component. -/

public section

open Polynomial MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem sum_endpoint_costs {n : ℕ} (L R : Fin (n+1) → ℝ)
    (hL : L 0 = 0) (hR : R (Fin.last n) = 0) :
    (∑ i : Fin n, (R i.castSucc + L i.succ)) = ∑ v : Fin (n+1), (L v + R v) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fin.sum_univ_succ L, Fin.sum_univ_castSucc R, hL, hR, zero_add, add_zero]
  exact add_comm _ _

/-- On every long slab, correct the actual projected scalar polynomial to
length-weighted long-long traces, the unchanged long trace at a short neighbor,
g₀ initially, and its original trace terminally. The total modal graph energy
of these corrections is at most three times the actual initial and interface
penalties. No grading, endpoint-amplitude, continuity or cost premise is used. -/
theorem heatSpectralLongSlab_assembly_internal {T : {t : ℝ // 0<t}}
    (I : TimePartition T) {eig : ℝ} (heig : 0<eig)
    (B : Fin I.slabCount → ℝ[X]) (g₀ : ℝ) :
    let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
    let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
    let bL : Fin (I.slabCount+1) → ℝ := Fin.cases g₀ (fun i => (B i).eval (I.cut i.succ))
    let bR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 (fun i => (B i).eval (I.cut i.castSucc))
    let z := fun v : Fin (I.slabCount+1) =>
      if v=0 then g₀ else
      if 1≤eig*sL v ∧ 1≤eig*sR v then (sL v*bL v+sR v*bR v)/(sL v+sR v)
      else if 1≤eig*sL v then bL v else bR v
    let initial := if 1≤eig*I.slabLength ⟨0,I.slabCount_pos⟩ then
      eig*I.slabLength ⟨0,I.slabCount_pos⟩*(g₀-(B ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0
    let jump := fun v : Fin (I.slabCount+1) =>
      if 1≤eig*sL v ∧ 1≤eig*sR v then
        eig*min (sL v) (sR v)*(bL v-bR v)^2 else 0
    ∃ A : Fin I.slabCount → ℝ[X],
      (∀ i, (A i).natDegree≤1) ∧
      (∀ i, 1≤eig*I.slabLength i →
        (B i+A i).eval (I.cut i.castSucc)=z i.castSucc ∧
        (B i+A i).eval (I.cut i.succ)=z i.succ) ∧
      (∀ i, eig*I.slabLength i<1 → A i=0) ∧
      (∑ i : Fin I.slabCount, if 1≤eig*I.slabLength i then
        eig*(∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).eval t)^2)+
        eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).derivative.eval t)^2)
        else 0) ≤ 3*(initial+∑ v, jump v) := by
  intro sL sR bL bR z initial jump
  classical
  let A := fun i : Fin I.slabCount => if 1≤eig*I.slabLength i then
    heatSpectralAffineCorrectionInternal (I.cut i.castSucc) (I.slabLength i)
      (z i.castSucc-(B i).eval (I.cut i.castSucc)) (z i.succ-(B i).eval (I.cut i.succ))
    else 0
  have hs (i : Fin I.slabCount) : 0<I.slabLength i :=
    sub_pos.mpr (I.cut_strictMono i.castSucc_lt_succ)
  have hend (i : Fin I.slabCount) : I.cut i.castSucc+I.slabLength i=I.cut i.succ := by
    dsimp [TimePartition.slabLength]
    ring
  let cL := fun v : Fin (I.slabCount+1) =>
    if 1≤eig*sL v then eig*sL v*(z v-bL v)^2 else 0
  let cR := fun v : Fin (I.slabCount+1) =>
    if 1≤eig*sR v then eig*sR v*(z v-bR v)^2 else 0
  have hL0 : cL 0=0 := by simp [cL,sL]
  have hRlast : cR (Fin.last I.slabCount)=0 := by simp [cR,sR]
  have hsR0 : sR 0=I.slabLength ⟨0,I.slabCount_pos⟩ := by
    change sR (⟨0,I.slabCount_pos⟩ : Fin I.slabCount).castSucc = _
    simp only [sR,Fin.lastCases_castSucc]
  have hbR0 : bR 0=(B ⟨0,I.slabCount_pos⟩).eval 0 := by
    change bR (⟨0,I.slabCount_pos⟩ : Fin I.slabCount).castSucc = _
    simp only [bR,Fin.lastCases_castSucc]
    exact congrArg (B ⟨0,I.slabCount_pos⟩).eval I.cut_zero
  have hz0 : z 0=g₀ := by simp only [z,ite_eq_left rfl]
  have hjump0 : jump 0=0 := by
    have hlnot : ¬1≤eig*sL 0 := by simp [sL]
    simp only [jump,hlnot,false_and,ite_false]
  have hcostR (i : Fin I.slabCount) : cR i.castSucc =
      if 1≤eig*I.slabLength i then
        eig*I.slabLength i*(z i.castSucc-(B i).eval (I.cut i.castSucc))^2 else 0 := by
    simp only [cR,sR,bR,Fin.lastCases_castSucc]
  have hcostL (i : Fin I.slabCount) : cL i.succ =
      if 1≤eig*I.slabLength i then
        eig*I.slabLength i*(z i.succ-(B i).eval (I.cut i.succ))^2 else 0 := by
    simp only [cL,sL,bL,Fin.cases_succ]
    rfl
  have hnode (v : Fin (I.slabCount+1)) :
      cL v+cR v ≤ (if v=0 then initial else 0)+jump v := by
    by_cases hv : v=0
    · subst v
      rw [hL0,hjump0,zero_add,add_zero,ite_eq_left rfl]
      change (if 1≤eig*sR 0 then eig*sR 0*(z 0-bR 0)^2 else 0) ≤ initial
      rw [hz0,hsR0,hbR0]
    · by_cases hl : 1≤eig*sL v
      · by_cases hr : 1≤eig*sR v
        · have hsl := (mul_pos_iff_of_pos_left heig).mp (zero_lt_one.trans_le hl)
          have hsr := (mul_pos_iff_of_pos_left heig).mp (zero_lt_one.trans_le hr)
          have hw := heatSpectralInterfaceCorrection_internal heig hsl hsr (bL v) (bR v)
          simpa [cL,cR,z,jump,hv,hl,hr] using hw.1.trans_le hw.2
        · simp [cL,cR,z,jump,hv,hl,hr]
      · by_cases hr : 1≤eig*sR v <;> simp [cL,cR,z,jump,hv,hl,hr]
  have hcost : (∑ i : Fin I.slabCount, (cR i.castSucc+cL i.succ)) ≤ initial+∑ v, jump v := by
    rw [sum_endpoint_costs cL cR hL0 hRlast]
    exact (Finset.sum_le_sum (fun v _ => hnode v)).trans_eq (by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true])
  refine ⟨A,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : 1≤eig*I.slabLength i
    · simp only [A,ite_eq_left hi]
      dsimp [heatSpectralAffineCorrectionInternal]
      compute_degree
    · simp only [A,ite_eq_right hi,natDegree_zero,Nat.zero_le]
  · intro i hi
    have hp := heatSpectralAffineCorrection_endpoints_internal (hs i) (I.cut i.castSucc)
      (z i.castSucc-(B i).eval (I.cut i.castSucc)) (z i.succ-(B i).eval (I.cut i.succ))
    have hpR := hp.2
    rw [hend i] at hpR
    simp only [A,ite_eq_left hi,Polynomial.eval_add]
    constructor
    · rw [hp.1]
      ring
    · rw [hpR]
      ring
  · intro i hi
    exact ite_eq_right (not_le.mpr hi)
  · have heach (i : Fin I.slabCount) :
        (if 1≤eig*I.slabLength i then
          eig*(∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).eval t)^2)+
          eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).derivative.eval t)^2)
          else 0) ≤ 3*(cR i.castSucc+cL i.succ) := by
      rw [hcostR i,hcostL i]
      by_cases hi : 1≤eig*I.slabLength i
      · have he := heatSpectralAffineCorrection_long_energy_internal heig (hs i) hi (I.cut i.castSucc)
          (z i.castSucc-(B i).eval (I.cut i.castSucc)) (z i.succ-(B i).eval (I.cut i.succ))
        dsimp only at he
        rw [hend i] at he
        simp only [A,ite_eq_left hi]
        exact he.trans_eq (by ring)
      · simp only [ite_eq_right hi,zero_add,mul_zero,le_refl]
    calc
      _ ≤ ∑ i : Fin I.slabCount, 3*(cR i.castSucc+cL i.succ) :=
        Finset.sum_le_sum (fun i _ => heach i)
      _ = 3*(∑ i : Fin I.slabCount, (cR i.castSucc+cL i.succ)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by norm_num)

end SpaceTimeOptimality.Optimality
