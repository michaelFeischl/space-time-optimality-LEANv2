module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralPartitionMomentDiscrepancyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralLongSlabAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunsAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralScalarLiftEndpointInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralScalarLiftEnergyInternal

/-! Scalar temporal lift from the same actual partition moments and fine data. -/
public section
open MeasureTheory Set Polynomial
namespace SpaceTimeOptimality.Optimality

/-- A scalar modal lift, with genuine moment and derivative witnesses retained,
all physical endpoint constraints and actual uniform graph-energy bounds. -/
theorem TimePartition.spectralScalarLift_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : {t : ℝ // 0 < t}} (F : TimePartition T)
    (U : Fin F.slabCount → PolynomialModule ℝ E) (v : ℝ → E)
    (hc : ContinuousOn v (Icc 0 T.val))
    (hv : ∀ q t, t ∈ Icc (F.cut q.castSucc) (F.cut q.succ) →
      v t = PolynomialModule.eval t (U q))
    (I : TimePartition T) (Cg : {c : ℝ // 1 ≤ c}) (hgrad : I.IsForwardGraded Cg)
    {eig : ℝ} (heig : 0 < eig) (k : ℕ) (hk : 1 ≤ k) (L : E →L[ℝ] ℝ) :
    ∃ u : (i : Fin I.slabCount) → Lp E 2 (volume.restrict (I.slab i)),
    ∃ B : Fin I.slabCount → PolynomialModule ℝ E,
    ∃ g : (i : Fin I.slabCount) → Lp ℝ 2
      (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
    ∃ w : Fin I.slabCount → ℝ[X],
      let b := fun i => PolynomialModule.equivPolynomial
        (PolynomialModule.map ℝ L.toLinearMap (B i))
      let d := fun i t => L (v t - PolynomialModule.eval t (B i))
      let energy := fun i => eig * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ), (d i t)^2)
        + eig⁻¹ * ‖g i‖^2
      let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
      let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
      let bL : Fin (I.slabCount+1) → ℝ :=
        Fin.cases (L (v 0)) (fun i => (b i).eval (I.cut i.succ))
      let bR : Fin (I.slabCount+1) → ℝ :=
        Fin.lastCases 0 (fun i => (b i).eval (I.cut i.castSucc))
      let initial := if 1 ≤ eig * I.slabLength ⟨0,I.slabCount_pos⟩ then
        eig * I.slabLength ⟨0,I.slabCount_pos⟩ *
          (L (v 0) - (b ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0
      let jump := fun x : Fin (I.slabCount+1) =>
        if 1 ≤ eig*sL x ∧ 1 ≤ eig*sR x then
          eig * min (sL x) (sR x) * (bL x - bR x)^2 else 0
      let J := initial + ∑ x, jump x
      let corr := fun i =>
        eig * (∫ t in I.cut i.castSucc..I.cut i.succ, ((w i-b i).eval t)^2) +
        eig⁻¹ * (∫ t in I.cut i.castSucc..I.cut i.succ, ((w i-b i).derivative.eval t)^2)
      (∀ i, ⇑(u i) =ᵐ[volume.restrict (I.slab i)] v ∧
        IsHeatTimeMomentOnInternal (I.cut i.castSucc) (I.cut i.succ)
          (I.cut_strictMono i.castSucc_lt_succ) k (u i) (B i)) ∧
      (∀ i q, ∀ᵐ t ∂volume.restrict
        (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
        g i t = L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i)))) ∧
      (∀ i, (b i).natDegree ≤ k ∧ ∀ t, (b i).eval t = L (PolynomialModule.eval t (B i))) ∧
      (∀ i, (w i).natDegree ≤ k) ∧
      (∀ i j, i.succ = j.castSucc →
        (w i).eval (I.cut i.succ) = (w j).eval (I.cut j.castSucc)) ∧
      (w ⟨0,I.slabCount_pos⟩).eval 0 = L (v 0) ∧
      (∑ i, corr i) ≤ 64 * (1+Cg.val^2) * (∑ i, energy i) + 3*J ∧
      (∑ i, (corr i +
        eig * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ), ((w i).eval t-L (v t))^2) +
        eig⁻¹ * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          ((w i-b i).derivative.eval t-g i t)^2))) ≤
        200 * (1+Cg.val^2) * ((∑ i, energy i)+J) := by
  classical
  obtain ⟨u,B,g,A,hm,hg,hAdeg,hA,hAlong,hAcost,hTrace⟩ :=
    F.spectralPartitionMomentDiscrepancy_internal U v hc hv I heig k hk L
  let b : Fin I.slabCount → ℝ[X] := fun i => PolynomialModule.equivPolynomial
    (PolynomialModule.map ℝ L.toLinearMap (B i))
  have hb (i) : (b i).natDegree≤k ∧ ∀ t, (b i).eval t=L (PolynomialModule.eval t (B i)) :=
    heatSpectralScalarLift_scalarize_internal L (B i) k (hm i).2.1
  let G := fun t => L (v t)
  let d := fun i t => L (v t-PolynomialModule.eval t (B i))
  let en := fun i => eig*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),(d i t)^2)+eig⁻¹*‖g i‖^2
  let pe := fun (i : Fin I.slabCount) (P : ℝ[X]) =>
    eig*(∫ t in I.cut i.castSucc..I.cut i.succ,(P.eval t)^2)+
    eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ,(P.derivative.eval t)^2)
  have hd (i t) : d i t=G t-(b i).eval t := by
    rw [(hb i).2 t]
    exact map_sub L _ _
  obtain ⟨S,hSdeg,hSlong,hSS,hS0,hLS,hSL,hScost⟩ :=
    heatSpectralShortRuns_assembly_internal I Cg hgrad heig b G
  obtain ⟨C,hCdeg,hC,hCshort,hCcost⟩ :=
    heatSpectralLongSlab_assembly_internal I heig b (G 0)
  let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
  let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
  let bL : Fin (I.slabCount+1) → ℝ := Fin.cases (G 0) (fun i => (b i).eval (I.cut i.succ))
  let bR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 (fun i => (b i).eval (I.cut i.castSucc))
  let initial := if 1≤eig*I.slabLength ⟨0,I.slabCount_pos⟩ then
    eig*I.slabLength ⟨0,I.slabCount_pos⟩*(G 0-(b ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0
  let jump := fun x : Fin (I.slabCount+1) => if 1≤eig*sL x ∧ 1≤eig*sR x then
    eig*min (sL x) (sR x)*(bL x-bR x)^2 else 0
  let J := initial+∑ x,jump x
  let D := 1+Cg.val^2
  let w := fun i => b i+if eig*I.slabLength i<1 then A i+S i else C i
  have hA' : ∀ i,eig*I.slabLength i<1 →
      (A i).eval (I.cut i.castSucc)=G (I.cut i.castSucc)-(b i).eval (I.cut i.castSucc) ∧
      (A i).eval (I.cut i.succ)=G (I.cut i.succ)-(b i).eval (I.cut i.succ) := by
    intro i hi
    simpa only [(hb i).2,map_sub] using hA i hi
  have hend := heatSpectralScalarLift_endpoints_internal I b A S C G hA' hSS hS0 hLS hSL hC
  have hdegree (i) : (w i).natDegree≤k := by
    apply (natDegree_add_le _ _).trans
    apply max_le (hb i).1
    by_cases hi : eig*I.slabLength i<1
    · simp only [ite_eq_left hi]
      exact (natDegree_add_le _ _).trans (max_le (hAdeg i).2 ((hSdeg i).trans hk))
    · simp only [ite_eq_right hi]
      exact (hCdeg i).trans hk
  have hen (i) : 0≤en i := add_nonneg
    (mul_nonneg heig.le (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg (inv_pos.mpr heig).le (sq_nonneg _))
  have hD : 1≤D := le_add_of_nonneg_right (sq_nonneg _)
  have hSbound :
      (∑ i : Fin I.slabCount,if eig*I.slabLength i<1 then pe i (S i) else 0) ≤
      32*D*(∑ i : Fin I.slabCount,if 1≤eig*I.slabLength i then en i else 0) := by
    have ht : (∑ i : Fin I.slabCount,if 1≤eig*I.slabLength i then
        ((b i).eval (I.cut i.castSucc)-G (I.cut i.castSucc))^2+
        ((b i).eval (I.cut i.succ)-G (I.cut i.succ))^2 else 0) ≤
        4*(∑ i : Fin I.slabCount,if 1≤eig*I.slabLength i then en i else 0) := by
      change (∑ i : Fin I.slabCount, if 1≤eig*I.slabLength i then
        (d i (I.cut i.castSucc))^2+(d i (I.cut i.succ))^2 else 0) ≤
        4*(∑ i : Fin I.slabCount,if 1≤eig*I.slabLength i then en i else 0) at hTrace
      simpa only [hd,sub_sq_comm] using hTrace
    exact hScost.trans ((mul_le_mul_of_nonneg_left ht (by positivity : 0≤8*D)).trans_eq (by ring))
  let ES := ∑ i : Fin I.slabCount,if eig*I.slabLength i<1 then en i else 0
  let EL := ∑ i : Fin I.slabCount,if 1≤eig*I.slabLength i then en i else 0
  have hES : 0≤ES := Finset.sum_nonneg (fun i _ => by split_ifs; exact hen i; exact le_rfl)
  have hsplit : ES+EL=∑ i,en i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : eig*I.slabLength i<1
    · simp only [ite_eq_left hi,ite_eq_right (not_le.mpr hi),add_zero]
    · simp only [ite_eq_right hi,ite_eq_left (le_of_not_gt hi),zero_add]
  have hdiff (i) : w i-b i=if eig*I.slabLength i<1 then A i+S i else C i := by
    dsimp only [w]
    abel
  have hpoint (i) : pe i (w i-b i) ≤
      2*(if eig*I.slabLength i<1 then pe i (A i) else 0)+
      2*(if eig*I.slabLength i<1 then pe i (S i) else 0)+
      (if 1≤eig*I.slabLength i then pe i (C i) else 0) := by
    rw [hdiff]
    by_cases hi : eig*I.slabLength i<1
    · simp only [ite_eq_left hi,ite_eq_right (not_le.mpr hi),add_zero]
      exact heatSpectralPolynomial_energy_add_le_internal
        (I.cut_strictMono i.castSucc_lt_succ).le heig (A i) (S i)
    · simp only [ite_eq_right hi,ite_eq_left (le_of_not_gt hi),mul_zero,zero_add,le_refl]
  have hQ : (∑ i,pe i (w i-b i)) ≤64*D*(∑ i,en i)+3*J := by
    have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hpoint i)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
    have ha : (∑ i : Fin I.slabCount,if eig*I.slabLength i<1 then pe i (A i) else 0)≤6*ES := hAcost
    have hl : (∑ i : Fin I.slabCount,if 1≤eig*I.slabLength i then pe i (C i) else 0)≤3*J := hCcost
    have hh : (∑ i,pe i (w i-b i))≤12*ES+64*D*EL+3*J := by
      nlinarith only [hs,ha,hl,hSbound]
    have hsmall : 12*ES≤64*D*ES := mul_le_mul_of_nonneg_right (by linarith only [hD]) hES
    calc
      _ ≤12*ES+64*D*EL+3*J := hh
      _ ≤64*D*(ES+EL)+3*J := by nlinarith only [hsmall]
      _ = _ := by rw [hsplit]
  have hJ : 0≤J := by
    have hs (i : Fin I.slabCount) : 0≤I.slabLength i :=
      (sub_pos.mpr (I.cut_strictMono i.castSucc_lt_succ)).le
    have hsL (x) : 0≤sL x := by
      refine Fin.cases ?_ (fun i => ?_) x
      · simp only [sL,Fin.cases_zero,le_refl]
      · exact hs i
    have hsR (x) : 0≤sR x := by
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp only [sR,Fin.lastCases_last,le_refl]
      · simpa only [sR,Fin.lastCases_castSucc] using hs i
    apply add_nonneg
    · dsimp only [initial]
      split_ifs
      · exact mul_nonneg (mul_nonneg heig.le (hs _)) (sq_nonneg _)
      · exact le_rfl
    · apply Finset.sum_nonneg
      intro x _
      dsimp only [jump]
      split_ifs
      · exact mul_nonneg (mul_nonneg heig.le (le_min (hsL x) (hsR x))) (sq_nonneg _)
      · exact le_rfl
  have cut_mem (q : Fin (I.slabCount+1)) : I.cut q∈Icc 0 T.val := by
    constructor
    · rw [← I.cut_zero]
      exact I.cut_strictMono.monotone (Fin.zero_le _)
    · rw [← I.cut_last]
      exact I.cut_strictMono.monotone (Fin.le_last _)
  have herror (i) :
      eig*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),((w i).eval t-L (v t))^2)+
      eig⁻¹*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),((w i-b i).derivative.eval t-g i t)^2) ≤
        2*pe i (w i-b i)+2*en i := by
    have hc' : ContinuousOn (d i) (Icc (I.cut i.castSucc) (I.cut i.succ)) :=
      L.continuous.comp_continuousOn
        ((hc.mono (Icc_subset_Icc (cut_mem i.castSucc).1 (cut_mem i.succ).2)).sub
          (heatTemporalPolynomial_eval_continuous_internal (B i)).continuousOn)
    have h := heatSpectralScalarLift_error_energy_internal
      (I.cut_strictMono i.castSucc_lt_succ) heig (w i-b i) (d i) hc' (g i)
    have he (t) : (w i-b i).eval t-d i t=(w i).eval t-L (v t) := by
      rw [Polynomial.eval_sub,hd]
      ring
    simpa only [he] using h
  have htotal : (∑ i : Fin I.slabCount,(pe i (w i-b i)+
      eig*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),((w i).eval t-L (v t))^2)+
      eig⁻¹*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),((w i-b i).derivative.eval t-g i t)^2))) ≤
        200*D*((∑ i,en i)+J) := by
    apply heatSpectralScalarLift_constants_internal hD
      (Finset.sum_nonneg (fun i _ => hen i)) hJ hQ
    have hh : ∀ i : Fin I.slabCount,
        pe i (w i-b i)+eig*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),((w i).eval t-L (v t))^2)+
        eig⁻¹*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),((w i-b i).derivative.eval t-g i t)^2) ≤
          3*pe i (w i-b i)+2*en i := by
      intro i
      linarith only [herror i]
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum] using
      Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hh i)
  exact ⟨u,B,g,w,hm,hg,hb,hdegree,hend.1,hend.2,hQ,htotal⟩

end SpaceTimeOptimality.Optimality
