module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralScalarLiftInternal

/-! Simultaneous scalar lifts with one actual Hilbert moment family. -/
public section
open MeasureTheory Set Polynomial
namespace SpaceTimeOptimality.Optimality

/-- All prescribed finite scalar modes use the same actual L² restrictions
and the same full Hilbert moment polynomials, including an empty mode set. -/
theorem TimePartition.spectralScalarLiftFamily_internal
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι] {T : {t : ℝ // 0 < t}} (F : TimePartition T)
    (U : Fin F.slabCount → PolynomialModule ℝ E) (v : ℝ → E)
    (hc : ContinuousOn v (Icc 0 T.val))
    (hv : ∀ q t, t ∈ Icc (F.cut q.castSucc) (F.cut q.succ) →
      v t = PolynomialModule.eval t (U q))
    (I : TimePartition T) (Cg : {c : ℝ // 1 ≤ c}) (hgrad : I.IsForwardGraded Cg)
    (k : ℕ) (hk : 1 ≤ k) (eig : ι → ℝ) (heig : ∀ m, 0 < eig m)
    (L : ι → E →L[ℝ] ℝ) :
    ∃ u : (i : Fin I.slabCount) → Lp E 2 (volume.restrict (I.slab i)),
    ∃ B : Fin I.slabCount → PolynomialModule ℝ E,
    ∃ g : ι → (i : Fin I.slabCount) → Lp ℝ 2
      (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
    ∃ w : ι → Fin I.slabCount → ℝ[X],
      (∀ i, ⇑(u i) =ᵐ[volume.restrict (I.slab i)] v ∧
        IsHeatTimeMomentOnInternal (I.cut i.castSucc) (I.cut i.succ)
          (I.cut_strictMono i.castSucc_lt_succ) k (u i) (B i)) ∧
      ∀ m : ι,
      let b := fun i => PolynomialModule.equivPolynomial
        (PolynomialModule.map ℝ (L m).toLinearMap (B i))
      let d := fun i t => (L m) (v t - PolynomialModule.eval t (B i))
      let energy := fun i => (eig m) * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ), (d i t)^2)
        + (eig m)⁻¹ * ‖(g m) i‖^2
      let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
      let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
      let bL : Fin (I.slabCount+1) → ℝ :=
        Fin.cases ((L m) (v 0)) (fun i => (b i).eval (I.cut i.succ))
      let bR : Fin (I.slabCount+1) → ℝ :=
        Fin.lastCases 0 (fun i => (b i).eval (I.cut i.castSucc))
      let initial := if 1 ≤ (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ then
        (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ *
          ((L m) (v 0) - (b ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0
      let jump := fun x : Fin (I.slabCount+1) =>
        if 1 ≤ (eig m)*sL x ∧ 1 ≤ (eig m)*sR x then
          (eig m) * min (sL x) (sR x) * (bL x - bR x)^2 else 0
      let J := initial + ∑ x, jump x
      let corr := fun i =>
        (eig m) * (∫ t in I.cut i.castSucc..I.cut i.succ, (((w m) i-b i).eval t)^2) +
        (eig m)⁻¹ * (∫ t in I.cut i.castSucc..I.cut i.succ, (((w m) i-b i).derivative.eval t)^2)
      (∀ i q, ∀ᵐ t ∂volume.restrict
        (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
        (g m) i t = (L m) (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i)))) ∧
      (∀ i, (b i).natDegree ≤ k ∧ ∀ t, (b i).eval t = (L m) (PolynomialModule.eval t (B i))) ∧
      (∀ i, ((w m) i).natDegree ≤ k) ∧
      (∀ i j, i.succ = j.castSucc →
        ((w m) i).eval (I.cut i.succ) = ((w m) j).eval (I.cut j.castSucc)) ∧
      ((w m) ⟨0,I.slabCount_pos⟩).eval 0 = (L m) (v 0) ∧
      (∑ i, corr i) ≤ 64 * (1+Cg.val^2) * (∑ i, energy i) + 3*J ∧
      (∑ i, (corr i +
        (eig m) * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ), (((w m) i).eval t-(L m) (v t))^2) +
        (eig m)⁻¹ * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          (((w m) i-b i).derivative.eval t-(g m) i t)^2))) ≤
        200 * (1+Cg.val^2) * ((∑ i, energy i)+J) := by
  classical
  obtain ⟨u,B,_,_,hm,_⟩ := F.spectralPartitionMomentDiscrepancy_internal
    U v hc hv I (eig:=1) (by norm_num) k hk (0 : E →L[ℝ] ℝ)
  have per_mode (m : ι) :
      ∃ gm : (i : Fin I.slabCount) → Lp ℝ 2
        (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
      ∃ wm : Fin I.slabCount → ℝ[X],
      let b := fun i => PolynomialModule.equivPolynomial
        (PolynomialModule.map ℝ (L m).toLinearMap (B i))
      let d := fun i t => (L m) (v t - PolynomialModule.eval t (B i))
      let energy := fun i => (eig m) * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ), (d i t)^2)
        + (eig m)⁻¹ * ‖gm i‖^2
      let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
      let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
      let bL : Fin (I.slabCount+1) → ℝ :=
        Fin.cases ((L m) (v 0)) (fun i => (b i).eval (I.cut i.succ))
      let bR : Fin (I.slabCount+1) → ℝ :=
        Fin.lastCases 0 (fun i => (b i).eval (I.cut i.castSucc))
      let initial := if 1 ≤ (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ then
        (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ *
          ((L m) (v 0) - (b ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0
      let jump := fun x : Fin (I.slabCount+1) =>
        if 1 ≤ (eig m)*sL x ∧ 1 ≤ (eig m)*sR x then
          (eig m) * min (sL x) (sR x) * (bL x - bR x)^2 else 0
      let J := initial + ∑ x, jump x
      let corr := fun i =>
        (eig m) * (∫ t in I.cut i.castSucc..I.cut i.succ, ((wm i-b i).eval t)^2) +
        (eig m)⁻¹ * (∫ t in I.cut i.castSucc..I.cut i.succ, ((wm i-b i).derivative.eval t)^2)
      (∀ i q, ∀ᵐ t ∂volume.restrict
        (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
        gm i t = (L m) (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i)))) ∧
      (∀ i, (b i).natDegree ≤ k ∧ ∀ t, (b i).eval t = (L m) (PolynomialModule.eval t (B i))) ∧
      (∀ i, (wm i).natDegree ≤ k) ∧
      (∀ i j, i.succ = j.castSucc →
        (wm i).eval (I.cut i.succ) = (wm j).eval (I.cut j.castSucc)) ∧
      (wm ⟨0,I.slabCount_pos⟩).eval 0 = (L m) (v 0) ∧
      (∑ i, corr i) ≤ 64 * (1+Cg.val^2) * (∑ i, energy i) + 3*J ∧
      (∑ i, (corr i +
        (eig m) * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ), ((wm i).eval t-(L m) (v t))^2) +
        (eig m)⁻¹ * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          ((wm i-b i).derivative.eval t-gm i t)^2))) ≤
        200 * (1+Cg.val^2) * ((∑ i, energy i)+J) := by
    obtain ⟨um,Bm,gm,wm,hmm,hrest⟩ :=
      F.spectralScalarLift_internal U v hc hv I Cg hgrad (heig m) k hk (L m)
    have hu : um=u := by
      funext i
      exact Lp.ext ((hmm i).1.trans (hm i).1.symm)
    subst um
    have hB : Bm=B := by
      funext i
      exact (heatTimeMomentOn_existsUnique_internal
        (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ) k (u i)).unique
        (hmm i).2 (hm i).2
    subst Bm
    exact ⟨gm,wm,hrest⟩
  choose g w hmode using per_mode
  exact ⟨u,B,g,w,hm,hmode⟩

end SpaceTimeOptimality.Optimality
