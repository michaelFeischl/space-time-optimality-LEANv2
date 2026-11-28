module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralPartitionMomentDiscrepancyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralLongSlabAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunsAssemblyInternal

/-! Scalarization and endpoint algebra for the scalar temporal lift. -/
public section
open MeasureTheory Set Polynomial
namespace SpaceTimeOptimality.Optimality

/-- Scalarizing the genuine polynomial module preserves evaluation and its
coefficient degree bound. -/
theorem heatSpectralScalarLift_scalarize_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →L[ℝ] ℝ) (P : PolynomialModule ℝ E) (k : ℕ)
    (hp : ∀ n, k < n → P.coeff n = 0) :
    let b := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L.toLinearMap P)
    b.natDegree ≤ k ∧ ∀ t, b.eval t = L (PolynomialModule.eval t P) := by
  intro b
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    change L (P.coeff n) = 0
    rw [hp n hn, map_zero]
  · intro t
    have hs (p : PolynomialModule ℝ ℝ) :
        (PolynomialModule.equivPolynomial p).eval t = PolynomialModule.eval t p := by
      simp only [Polynomial.eval_eq_sum, PolynomialModule.eval]
      change p.coeff.sum (fun e a => a*t^e) = p.coeff.sum (fun e a => t^e • a)
      simp only [smul_eq_mul, mul_comm]
    exact (hs _).trans (PolynomialModule.eval_map ℝ L.toLinearMap P t)

/-- The three actually constructed corrections fit at all physical nodes.
The main lift produces every correction premise internally. -/
theorem heatSpectralScalarLift_endpoints_internal
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) {eig : ℝ}
    (b A S C : Fin I.slabCount → ℝ[X]) (G : ℝ → ℝ)
    (hA : ∀ i, eig*I.slabLength i < 1 →
      (A i).eval (I.cut i.castSucc) = G (I.cut i.castSucc)-(b i).eval (I.cut i.castSucc) ∧
      (A i).eval (I.cut i.succ) = G (I.cut i.succ)-(b i).eval (I.cut i.succ))
    (hSS : ∀ i j, i.succ=j.castSucc → eig*I.slabLength i<1 → eig*I.slabLength j<1 →
      (S i).eval (I.cut i.succ) = (S j).eval (I.cut j.castSucc))
    (hS0 : eig*I.slabLength ⟨0,I.slabCount_pos⟩<1 → (S ⟨0,I.slabCount_pos⟩).eval 0=0)
    (hLS : ∀ i j, i.succ=j.castSucc → 1≤eig*I.slabLength i → eig*I.slabLength j<1 →
      (S j).eval (I.cut j.castSucc) = (b i).eval (I.cut i.succ)-G (I.cut i.succ))
    (hSL : ∀ i j, i.succ=j.castSucc → eig*I.slabLength i<1 → 1≤eig*I.slabLength j →
      (S i).eval (I.cut i.succ) = (b j).eval (I.cut j.castSucc)-G (I.cut j.castSucc)) :
    let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
    let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
    let bL : Fin (I.slabCount+1) → ℝ := Fin.cases (G 0) (fun i => (b i).eval (I.cut i.succ))
    let bR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 (fun i => (b i).eval (I.cut i.castSucc))
    let z := fun x : Fin (I.slabCount+1) =>
      if x=0 then G 0 else
      if 1≤eig*sL x ∧ 1≤eig*sR x then (sL x*bL x+sR x*bR x)/(sL x+sR x)
      else if 1≤eig*sL x then bL x else bR x
    (∀ i, 1≤eig*I.slabLength i →
      (b i+C i).eval (I.cut i.castSucc)=z i.castSucc ∧
      (b i+C i).eval (I.cut i.succ)=z i.succ) →
    let w := fun i => b i + if eig*I.slabLength i<1 then A i+S i else C i
    (∀ i j, i.succ=j.castSucc → (w i).eval (I.cut i.succ)=(w j).eval (I.cut j.castSucc)) ∧
      (w ⟨0,I.slabCount_pos⟩).eval 0=G 0 := by
  intro sL sR bL bR z hC w
  have hshortL (i) (hi : eig*I.slabLength i<1) :
      (w i).eval (I.cut i.castSucc) = G (I.cut i.castSucc)+(S i).eval (I.cut i.castSucc) := by
    simp only [w, ite_eq_left hi, Polynomial.eval_add, (hA i hi).1]
    ring
  have hshortR (i) (hi : eig*I.slabLength i<1) :
      (w i).eval (I.cut i.succ) = G (I.cut i.succ)+(S i).eval (I.cut i.succ) := by
    simp only [w, ite_eq_left hi, Polynomial.eval_add, (hA i hi).2]
    ring
  have hlongL (i) (hi : 1≤eig*I.slabLength i) : (w i).eval (I.cut i.castSucc)=z i.castSucc := by
    simpa only [w,ite_eq_right (not_lt.mpr hi)] using (hC i hi).1
  have hlongR (i) (hi : 1≤eig*I.slabLength i) : (w i).eval (I.cut i.succ)=z i.succ := by
    simpa only [w,ite_eq_right (not_lt.mpr hi)] using (hC i hi).2
  constructor
  · intro i j hij
    have hn : i.succ ≠ (0 : Fin (I.slabCount+1)) := Fin.succ_ne_zero i
    have hsL : sL i.succ=I.slabLength i := by simp only [sL,Fin.cases_succ]
    have hsR : sR i.succ=I.slabLength j := by rw [hij]; simp only [sR,Fin.lastCases_castSucc]
    have hbL : bL i.succ=(b i).eval (I.cut i.succ) := by simp only [bL,Fin.cases_succ]
    have hbR : bR i.succ=(b j).eval (I.cut j.castSucc) := by rw [hij]; simp only [bR,Fin.lastCases_castSucc]
    by_cases hi : eig*I.slabLength i<1
    · by_cases hj : eig*I.slabLength j<1
      · rw [hshortR i hi,hshortL j hj,hSS i j hij hi hj,hij]
      · have hj' := le_of_not_gt hj
        rw [hshortR i hi,hlongL j hj',hSL i j hij hi hj']
        have hz : z i.succ=(b j).eval (I.cut j.castSucc) := by
          simp only [z,ite_eq_right hn,hsL,hsR,not_le.mpr hi,false_and,ite_false,hbR]
        rw [← hij,hz]
        rw [hij]
        ring
    · have hi' := le_of_not_gt hi
      by_cases hj : eig*I.slabLength j<1
      · rw [hlongR i hi',hshortL j hj,hLS i j hij hi' hj]
        have hz : z i.succ=(b i).eval (I.cut i.succ) := by
          simp only [z,ite_eq_right hn,hsL,hsR,hi',not_le.mpr hj,and_false,ite_false,ite_true,hbL]
        rw [hz,hij]
        ring
      · rw [hlongR i hi',hlongL j (le_of_not_gt hj),hij]
  · let i : Fin I.slabCount := ⟨0,I.slabCount_pos⟩
    have hcut : I.cut i.castSucc=0 := I.cut_zero
    by_cases hi : eig*I.slabLength i<1
    · have h := hshortL i hi
      rw [hcut,hS0 hi,add_zero] at h
      exact h
    · have h := hlongL i (le_of_not_gt hi)
      rw [hcut] at h
      exact h.trans (by simp only [z,show i.castSucc=0 from rfl,ite_true])

end SpaceTimeOptimality.Optimality
