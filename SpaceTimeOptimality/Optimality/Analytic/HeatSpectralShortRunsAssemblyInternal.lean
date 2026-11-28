module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralMaximalRunFamilyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunPhysicalSegmentInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunsSumInternal

/-! Simultaneous physical corrections on the actual maximal short runs.
A correction is chosen once per run, and unique coverage glues and sums it. -/

public section
open Polynomial MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The short-run boundary correction, with no prepared runs, amplitudes or cost
premise. The last endpoint of a terminal short run remains free. -/
theorem heatSpectralShortRuns_assembly_internal {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (Cg : {c : ℝ // 1 ≤ c}) (hgrad : I.IsForwardGraded Cg)
    {eig : ℝ} (heig : 0 < eig) (B : Fin I.slabCount → ℝ[X]) (g : ℝ → ℝ) :
    ∃ A : Fin I.slabCount → ℝ[X],
      (∀ i, (A i).natDegree ≤ 1) ∧
      (∀ i, 1 ≤ eig * I.slabLength i → A i = 0) ∧
      (∀ i j, i.succ = j.castSucc → eig * I.slabLength i < 1 →
        eig * I.slabLength j < 1 →
        (A i).eval (I.cut i.succ) = (A j).eval (I.cut j.castSucc)) ∧
      (eig * I.slabLength ⟨0, I.slabCount_pos⟩ < 1 →
        (A ⟨0, I.slabCount_pos⟩).eval 0 = 0) ∧
      (∀ i j, i.succ = j.castSucc → 1 ≤ eig * I.slabLength i →
        eig * I.slabLength j < 1 →
        (A j).eval (I.cut j.castSucc) =
          (B i).eval (I.cut i.succ) - g (I.cut i.succ)) ∧
      (∀ i j, i.succ = j.castSucc → eig * I.slabLength i < 1 →
        1 ≤ eig * I.slabLength j →
        (A i).eval (I.cut i.succ) =
          (B j).eval (I.cut j.castSucc) - g (I.cut j.castSucc)) ∧
      (∑ i : Fin I.slabCount, if eig * I.slabLength i < 1 then
        eig * (∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).eval t)^2) +
        eig⁻¹ * (∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).derivative.eval t)^2)
        else 0) ≤ 8 * (1 + Cg.val^2) *
        ∑ i : Fin I.slabCount, if 1 ≤ eig * I.slabLength i then
          ((B i).eval (I.cut i.castSucc) - g (I.cut i.castSucc))^2 +
          ((B i).eval (I.cut i.succ) - g (I.cut i.succ))^2 else 0 := by
  classical
  let short := fun i : Fin I.slabCount => eig * I.slabLength i < 1
  obtain ⟨runs, hruns, hcover, hcharge⟩ := heatSpectralMaximalRunFamily_internal short
  let Run := {r : ℕ × ℕ // r ∈ runs}
  have hb (r : Run) : r.val.1 < r.val.2 ∧ r.val.2 ≤ I.slabCount :=
    ⟨(hruns r.val r.property).1, (hruns r.val r.property).2.1⟩
  let a := fun r : Run => if h : 0 < r.val.1 then
    (B ⟨r.val.1-1, by have := hb r; omega⟩).eval
      (I.cut ⟨r.val.1, by have := hb r; omega⟩) -
      g (I.cut ⟨r.val.1, by have := hb r; omega⟩) else 0
  let b := fun r : Run => if h : r.val.2 < I.slabCount then
    (B ⟨r.val.2, h⟩).eval (I.cut ⟨r.val.2, by omega⟩) -
      g (I.cut ⟨r.val.2, by omega⟩) else 0
  let cut := fun r : Run => fun q : Fin (r.val.2-r.val.1+1) =>
    I.cut ⟨r.val.1+q.val, by have := hb r; omega⟩
  have hlocal (r : Run) :
      ∃ (v : Fin (r.val.2-r.val.1+1) → ℝ)
        (P : Fin (r.val.2-r.val.1) → ℝ[X]),
        v 0 = a r ∧ (r.val.1+(r.val.2-r.val.1) < I.slabCount →
          v (Fin.last (r.val.2-r.val.1)) = b r) ∧
        (∀ q, (P q).natDegree ≤ 1 ∧
          (P q).eval (cut r q.castSucc) = v q.castSucc ∧
          (P q).eval (cut r q.succ) = v q.succ) ∧
        (∑ q, (eig*(∫ t in cut r q.castSucc..cut r q.succ, ((P q).eval t)^2) +
          eig⁻¹*(∫ t in cut r q.castSucc..cut r q.succ, ((P q).derivative.eval t)^2)))
          ≤ 4*(1+Cg.val^2)*((a r)^2+(b r)^2) := by
    have hbr := hb r
    apply I.spectralShortSegment_correction_internal Cg hgrad heig r.val.1
      (r.val.2-r.val.1) (by omega) (by omega)
    · intro q
      exact le_of_lt ((hruns r.val r.property).2.2.1 _ (by dsimp; omega) (by dsimp; omega))
    · intro h
      exact le_of_not_gt ((hruns r.val r.property).2.2.2.2 _ (by dsimp; omega))
  choose v P hv₀ hv₁ hP hcost using hlocal
  let U := fun (r : Run) (i : Fin I.slabCount) =>
    if h : r.val.1 ≤ i.val ∧ i.val < r.val.2 then
      P r ⟨i.val-r.val.1, by omega⟩ else 0
  let A := fun i : Fin I.slabCount => ∑ r : Run, U r i
  have hA (r : Run) (i : Fin I.slabCount)
      (hl : r.val.1 ≤ i.val) (hu : i.val < r.val.2) :
      A i = P r ⟨i.val-r.val.1, by omega⟩ := by
    have hs := (hruns r.val r.property).2.2.1 i hl hu
    obtain ⟨s, hs, huniq⟩ := (hcover i).mp hs
    have heqr := huniq r.val ⟨r.property, hl, hu⟩
    dsimp only [A]
    rw [Finset.sum_eq_single r]
    · exact dite_eq_left ⟨hl, hu⟩
    · intro t ht hne
      apply dite_eq_right
      intro h
      exact hne (Subtype.ext ((huniq t.val ⟨t.property, h.1, h.2⟩).trans heqr.symm))
    · simp
  have hzero (i : Fin I.slabCount) (hi : ¬ short i) : A i = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    apply dite_eq_right
    intro h
    exact hi ((hruns r.val r.property).2.2.1 i h.1 h.2)
  have hvalue (r : Run) (i : Fin I.slabCount)
      (hl : r.val.1 ≤ i.val) (hu : i.val < r.val.2) :
      (A i).eval (I.cut i.castSucc) = v r (⟨i.val-r.val.1, by omega⟩ :
        Fin (r.val.2-r.val.1)).castSucc ∧
      (A i).eval (I.cut i.succ) = v r (⟨i.val-r.val.1, by omega⟩ :
        Fin (r.val.2-r.val.1)).succ := by
    rw [hA r i hl hu]
    have hcuts : cut r (⟨i.val-r.val.1, by omega⟩ : Fin (r.val.2-r.val.1)).castSucc =
        I.cut i.castSucc ∧
        cut r (⟨i.val-r.val.1, by omega⟩ : Fin (r.val.2-r.val.1)).succ = I.cut i.succ := by
      constructor <;> apply congrArg I.cut <;> apply Fin.ext <;> dsimp [cut] <;> omega
    simpa only [hcuts.1, hcuts.2] using (hP r ⟨i.val-r.val.1, by omega⟩).2
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hs : short i
    · obtain ⟨r, ⟨hr, hl, hu⟩, _⟩ := (hcover i).mp hs
      rw [hA ⟨r,hr⟩ i hl hu]
      exact (hP ⟨r,hr⟩ _).1
    · rw [hzero i hs]
      simp only [natDegree_zero, zero_le]
  · intro i hi
    exact hzero i (not_lt.mpr hi)
  · intro i j hij hi hj
    have hijv : i.val+1 = j.val := congrArg Fin.val hij
    obtain ⟨r, ⟨hr, hl, hu⟩, _⟩ := (hcover i).mp hi
    have hjl : r.1 ≤ j.val := by omega
    have hju : j.val < r.2 := by
      by_contra h
      have heq : j.val = r.2 := by omega
      exact (hruns r hr).2.2.2.2 j heq hj
    rw [(hvalue ⟨r,hr⟩ i hl hu).2, (hvalue ⟨r,hr⟩ j hjl hju).1]
    apply congrArg (v ⟨r,hr⟩)
    apply Fin.ext
    dsimp
    omega
  · intro hi
    obtain ⟨r, ⟨hr, hl, hu⟩, _⟩ := (hcover ⟨0,I.slabCount_pos⟩).mp hi
    have hl0 : r.1 = 0 := by simpa using hl
    have h := (hvalue ⟨r,hr⟩ ⟨0,I.slabCount_pos⟩ hl hu).1
    have hq : (⟨0-r.1, by omega⟩ : Fin (r.2-r.1)).castSucc = 0 := by
      apply Fin.ext
      simp
    rw [hq, hv₀] at h
    change (A ⟨0,I.slabCount_pos⟩).eval (I.cut ⟨0,Nat.zero_lt_succ _⟩) = a ⟨r,hr⟩ at h
    rw [I.cut_zero] at h
    simpa [a, hl0] using h
  · intro i j hij hi hj
    have hijv : i.val+1 = j.val := congrArg Fin.val hij
    obtain ⟨r, ⟨hr, hl, hu⟩, _⟩ := (hcover j).mp hj
    have heq : r.1 = j.val := by
      by_contra h
      have hil : r.1 ≤ i.val := by omega
      exact (not_lt.mpr hi) ((hruns r hr).2.2.1 i hil (by omega))
    have hp : 0 < r.1 := by omega
    have h := (hvalue ⟨r,hr⟩ j hl hu).1
    have hq : (⟨j.val-r.1, by omega⟩ : Fin (r.2-r.1)).castSucc = 0 := by
      apply Fin.ext
      dsimp
      omega
    rw [hq, hv₀] at h
    have hidx : (⟨r.1-1, by omega⟩ : Fin I.slabCount) = i := by apply Fin.ext; dsimp; omega
    have hcut : (⟨r.1, by omega⟩ : Fin (I.slabCount+1)) = i.succ := by apply Fin.ext; dsimp; omega
    simpa only [a, dite_eq_left hp, hidx, hcut] using h
  · intro i j hij hi hj
    have hijv : i.val+1 = j.val := congrArg Fin.val hij
    obtain ⟨r, ⟨hr, hl, hu⟩, _⟩ := (hcover i).mp hi
    have heq : r.2 = j.val := by
      by_contra h
      have hju : j.val < r.2 := by omega
      exact (not_lt.mpr hj) ((hruns r hr).2.2.1 j (by omega) hju)
    have hn : r.2 < I.slabCount := by omega
    have h := (hvalue ⟨r,hr⟩ i hl hu).2
    have hq : (⟨i.val-r.1, by omega⟩ : Fin (r.2-r.1)).succ = Fin.last (r.2-r.1) := by
      apply Fin.ext
      dsimp
      omega
    rw [hq, hv₁ _ (by dsimp; omega)] at h
    have hidx : (⟨r.2, hn⟩ : Fin I.slabCount) = j := by apply Fin.ext; dsimp; omega
    have hcut : (⟨r.2, by omega⟩ : Fin (I.slabCount+1)) = j.castSucc := by apply Fin.ext; dsimp; omega
    simpa only [b, dite_eq_left hn, hidx, hcut] using h
  · let F := fun i : Fin I.slabCount =>
      eig*(∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).eval t)^2) +
      eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).derivative.eval t)^2)
    let D := fun i : Fin I.slabCount =>
      ((B i).eval (I.cut i.castSucc)-g (I.cut i.castSucc))^2 +
      ((B i).eval (I.cut i.succ)-g (I.cut i.succ))^2
    let E := fun k : ℕ => if hk : k < I.slabCount then
      if 1 ≤ eig*I.slabLength ⟨k,hk⟩ then D ⟨k,hk⟩ else 0 else 0
    have hE (k : ℕ) (hk : k < I.slabCount) : 0 ≤ E k := by
      dsimp only [E]
      rw [dite_eq_left hk]
      split_ifs
      · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      · exact le_rfl
    have hsumcost : (∑ r : Run, ((a r)^2+(b r)^2)) ≤
        2 * ∑ i : Fin I.slabCount, if 1 ≤ eig*I.slabLength i then D i else 0 := by
      have hneighbor (r : Run) : (a r)^2+(b r)^2 ≤
          (if 0<r.val.1 then E (r.val.1-1) else 0) +
          (if r.val.2<I.slabCount then E r.val.2 else 0) := by
        have hbr := hb r
        apply add_le_add
        · by_cases hl : 0<r.val.1
          · have hidx : r.val.1-1<I.slabCount := by omega
            have hlong : 1≤eig*I.slabLength ⟨r.val.1-1,hidx⟩ :=
              le_of_not_gt ((hruns r.val r.property).2.2.2.1 _ (by dsimp; omega))
            have hc : (⟨r.val.1, by omega⟩ : Fin (I.slabCount+1)) =
                (⟨r.val.1-1,hidx⟩ : Fin I.slabCount).succ := by apply Fin.ext; dsimp; omega
            simp only [a, dite_eq_left hl, ite_eq_left hl, E, dite_eq_left hidx, ite_eq_left hlong, D, hc]
            exact le_add_of_nonneg_left (sq_nonneg _)
          · simp only [a, dite_eq_right hl, ite_eq_right hl, zero_pow (by decide : 2≠0), le_refl]
        · by_cases hn : r.val.2<I.slabCount
          · have hlong : 1≤eig*I.slabLength ⟨r.val.2,hn⟩ :=
              le_of_not_gt ((hruns r.val r.property).2.2.2.2 _ rfl)
            simp only [b, dite_eq_left hn, ite_eq_left hn, E, ite_eq_left hlong, D]
            exact le_add_of_nonneg_right (sq_nonneg _)
          · simp only [b, dite_eq_right hn, ite_eq_right hn, zero_pow (by decide : 2≠0), le_refl]
      have hc := hcharge E hE
      have hsub : (∑ r : Run, ((if 0<r.val.1 then E (r.val.1-1) else 0) +
          (if r.val.2<I.slabCount then E r.val.2 else 0))) =
          ∑ r ∈ runs, ((if 0<r.1 then E (r.1-1) else 0) +
            (if r.2<I.slabCount then E r.2 else 0)) := by
        exact (Finset.sum_subtype runs (fun _ => Iff.rfl)
          (fun r : ℕ × ℕ => (if 0<r.1 then E (r.1-1) else 0) +
            (if r.2<I.slabCount then E r.2 else 0))).symm
      have hfin : (∑ k ∈ Finset.range I.slabCount, E k) =
          ∑ i : Fin I.slabCount, if 1≤eig*I.slabLength i then D i else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [E, dite_eq_left i.isLt]
      exact (Finset.sum_le_sum (fun r _ => hneighbor r)).trans (by simpa only [hsub,hfin] using hc)
    have hrun (r : Run) :
        (∑ i : Fin I.slabCount, if r.val.1 ≤ i.val ∧ i.val < r.val.2 then F i else 0)
          ≤ 4*(1+Cg.val^2)*((a r)^2+(b r)^2) := by
      rw [← heatSpectral_run_interval_sum_internal (hb r).1 (hb r).2]
      have heq : (∑ q : Fin (r.val.2-r.val.1), F ⟨r.val.1+q.val, by have := hb r; omega⟩) =
          ∑ q : Fin (r.val.2-r.val.1),
          (eig*(∫ t in cut r q.castSucc..cut r q.succ, ((P r q).eval t)^2) +
          eig⁻¹*(∫ t in cut r q.castSucc..cut r q.succ, ((P r q).derivative.eval t)^2)) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hbr := hb r
        have hp := hA r ⟨r.val.1+q.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hqeq : (⟨r.val.1+q.val-r.val.1, by omega⟩ : Fin (r.val.2-r.val.1)) = q := by
          apply Fin.ext
          dsimp
          omega
        rw [hqeq] at hp
        dsimp only [F]
        rw [hp]
        rfl
      rw [heq]
      exact hcost r
    change (∑ i : Fin I.slabCount, if short i then F i else 0) ≤ _
    rw [heatSpectral_run_cover_sum_internal short runs
      (fun r hr => (hruns r hr).2.2.1) hcover F]
    calc
      _ ≤ ∑ r : Run, (4*(1+Cg.val^2)*((a r)^2+(b r)^2)) :=
        Finset.sum_le_sum (fun r _ => hrun r)
      _ = 4*(1+Cg.val^2)*(∑ r : Run, ((a r)^2+(b r)^2)) := (Finset.mul_sum ..).symm
      _ ≤ 4*(1+Cg.val^2)*(2*∑ i : Fin I.slabCount,
          if 1≤eig*I.slabLength i then D i else 0) :=
        mul_le_mul_of_nonneg_left hsumcost (by positivity)
      _ = _ := by dsimp only [D]; ring

end SpaceTimeOptimality.Optimality
