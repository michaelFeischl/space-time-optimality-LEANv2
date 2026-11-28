module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralHilbertLiftSynthesisInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralHilbertLiftEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralModalL2CoordinatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialCoarseDerivativeInternal

/-! A common finite-Hilbert spectral lift with actual vector derivative energy. -/
public section
open MeasureTheory Set Polynomial
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

/-- A basis chosen before all time data gives a continuous vector polynomial lift
with the actual Hilbert and restricted pivot-dual error energies. -/
theorem heatSpectral_hilbertLift_internal
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : E →L[ℝ] H) (hJ : Function.Injective J) :
    let N := Module.finrank ℝ E
    ∃ (eig : Fin N → ℝ) (φ : Fin N → E),
      let c := fun m => (innerSL ℝ (J (φ m))).comp J
      (∀ m, 0 < eig m) ∧
      (∀ x : E, (∑ m, c m x • φ m) = x) ∧
      (∀ a : Fin N → ℝ, ∀ m, c m (∑ j, a j • φ j) = a m) ∧
      (∀ x : E, ‖x‖^2 = ∑ m, eig m * (c m x)^2) ∧
      (∀ x : E, ‖J x‖^2 = ∑ m, (c m x)^2) ∧
      (∀ x : E, ‖(innerSL ℝ (J x)).comp J‖^2 =
        ∑ m, (eig m)⁻¹ * (c m x)^2) ∧
      ∀ {T : {t : ℝ // 0 < t}} (F : TimePartition T)
        (U : Fin F.slabCount → PolynomialModule ℝ E) (v : ℝ → E)
        (hc : ContinuousOn v (Icc 0 T.val))
        (hv : ∀ q t, t ∈ Icc (F.cut q.castSucc) (F.cut q.succ) →
          v t = PolynomialModule.eval t (U q))
        (I : TimePartition T) (Cg : {c : ℝ // 1 ≤ c})
        (hgrad : I.IsForwardGraded Cg) (k : ℕ) (hk : 1 ≤ k),
      ∃ u : (i : Fin I.slabCount) → Lp E 2 (volume.restrict (I.slab i)),
      ∃ B : Fin I.slabCount → PolynomialModule ℝ E,
      ∃ G : (i : Fin I.slabCount) → Lp E 2
        (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
      ∃ W : Fin I.slabCount → PolynomialModule ℝ E,
        let b := fun m i => PolynomialModule.equivPolynomial
          (PolynomialModule.map ℝ (c m).toLinearMap (B i))
        let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
        let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
        let bL := fun m => (Fin.cases (c m (v 0))
          (fun i => (b m i).eval (I.cut i.succ)) : Fin (I.slabCount+1) → ℝ)
        let bR := fun m => (Fin.lastCases 0
          (fun i => (b m i).eval (I.cut i.castSucc)) : Fin (I.slabCount+1) → ℝ)
        let penalty := fun m =>
          (if 1 ≤ (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ then
            (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ *
              (c m (v 0) - (b m ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0) +
          ∑ x : Fin (I.slabCount+1),
            if 1 ≤ (eig m)*sL x ∧ 1 ≤ (eig m)*sR x then
              (eig m) * min (sL x) (sR x) * (bL m x - bR m x)^2 else 0
        let energy := fun i =>
          (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
            ‖v t - PolynomialModule.eval t (B i)‖^2) +
          ∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
            ‖(innerSL ℝ (J (G i t))).comp J‖^2
        (∀ i, ⇑(u i) =ᵐ[volume.restrict (I.slab i)] v ∧
          IsHeatTimeMomentOnInternal (I.cut i.castSucc) (I.cut i.succ)
            (I.cut_strictMono i.castSucc_lt_succ) k (u i) (B i)) ∧
        (∀ i q, ∀ᵐ t ∂volume.restrict
          (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
          G i t = PolynomialModule.eval t
            (heatPolynomialModuleDerivativeInternal (U q-B i))) ∧
        (∀ i n, k < n → (W i).coeff n = 0) ∧
        (∀ i j, i.succ = j.castSucc →
          PolynomialModule.eval (I.cut i.succ) (W i) =
            PolynomialModule.eval (I.cut j.castSucc) (W j)) ∧
        PolynomialModule.eval 0 (W ⟨0,I.slabCount_pos⟩) = v 0 ∧
        (∑ i,
          ((∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
              ‖PolynomialModule.eval t (W i-B i)‖^2) +
           (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
              ‖(innerSL ℝ (J (PolynomialModule.eval t
                (heatPolynomialModuleDerivativeInternal (W i-B i))))).comp J‖^2) +
           (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
              ‖PolynomialModule.eval t (W i)-v t‖^2) +
           (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
              ‖(innerSL ℝ (J (PolynomialModule.eval t
                (heatPolynomialModuleDerivativeInternal (W i-B i))-G i t))).comp J‖^2))) ≤
          200 * (1+Cg.val^2) * ((∑ i, energy i) + ∑ m, penalty m) := by
  classical
  intro N
  obtain ⟨eig,φ,hpos,hrec,hcoord,hnorm,hmass,hdual,htime⟩ :=
    heatSpectral_modalL2Coordinates_internal J hJ
  refine ⟨eig,φ,hpos,hrec,hcoord,hnorm,hmass,hdual,?_⟩
  intro T F U v hc hv I Cg hgrad k hk
  let c := fun m => (innerSL ℝ (J (φ m))).comp J
  obtain ⟨u,B,g,w,hm,hmodes⟩ :=
    F.spectralScalarLiftFamily_internal U v hc hv I Cg hgrad k hk eig hpos c
  obtain ⟨G,hG,hunique⟩ := F.piecewisePolynomial_coarseDerivative_internal U v hv I B
  let b := fun m i => PolynomialModule.equivPolynomial
    (PolynomialModule.map ℝ (c m).toLinearMap (B i))
  let W := fun i => ∑ m, (w m i) • PolynomialModule.single ℝ 0 (φ m)
  have hs (i : Fin I.slabCount) := heatSpectral_polynomialSynthesis_internal
    φ c hcoord (fun m => w m i) k (fun m => (hmodes m).2.2.1 i)
  have hwe (m : Fin N) (i : Fin I.slabCount) (t : ℝ) :
      c m (PolynomialModule.eval t (W i)) = (w m i).eval t := (hs i).2.2 m t
  have hbe (m : Fin N) (i : Fin I.slabCount) (t : ℝ) :
      (b m i).eval t = c m (PolynomialModule.eval t (B i)) := (hmodes m).2.1 i |>.2 t
  have hde (m : Fin N) (i : Fin I.slabCount) (t : ℝ) :
      ((w m i-b m i).derivative.eval t) =
        c m (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i-B i))) := by
    apply heatSpectral_polynomialCoordinate_derivative_internal
    intro s
    rw [Polynomial.eval_sub,map_sub,map_sub,hwe,hbe]
  have hg (m : Fin N) (i : Fin I.slabCount) : g m i = (c m).compLp (G i) :=
    hunique i (c m) (g m i) ((hmodes m).1 i)
  have hgAE (m : Fin N) (i : Fin I.slabCount) :
      ∀ᵐ t ∂volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ)),
        g m i t = c m (G i t) := by
    rw [hg]
    exact (c m).coeFn_compLp (G i)
  refine ⟨u,B,G,W,hm,hG,(fun i => (hs i).1),?_,?_,?_⟩
  · intro i j hij
    rw [(hs i).2.1,(hs j).2.1]
    apply Finset.sum_congr rfl
    intro m _
    rw [(hmodes m).2.2.2.1 i j hij]
  · rw [(hs _).2.1]
    convert hrec (v 0) using 1
    apply Finset.sum_congr rfl
    intro m _
    rw [(hmodes m).2.2.2.2.1]
  · let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
    let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
    let bL := fun m => (Fin.cases (c m (v 0))
      (fun i => (b m i).eval (I.cut i.succ)) : Fin (I.slabCount+1) → ℝ)
    let bR := fun m => (Fin.lastCases 0
      (fun i => (b m i).eval (I.cut i.castSucc)) : Fin (I.slabCount+1) → ℝ)
    let penalty := fun m =>
      (if 1 ≤ (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ then
        (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ *
          (c m (v 0) - (b m ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0) +
      ∑ x : Fin (I.slabCount+1),
        if 1 ≤ (eig m)*sL x ∧ 1 ≤ (eig m)*sR x then
          (eig m) * min (sL x) (sR x) * (bL m x - bR m x)^2 else 0
    let energy := fun i =>
      (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
        ‖v t - PolynomialModule.eval t (B i)‖^2) +
      ∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
        ‖(innerSL ℝ (J (G i t))).comp J‖^2
    let scalarEnergy := fun m i =>
      eig m * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
        (c m (v t - PolynomialModule.eval t (B i)))^2) +
      (eig m)⁻¹ * ‖g m i‖^2
    let scalarLift := fun m i =>
      ((eig m) * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          ((w m i-b m i).eval t)^2) +
       (eig m)⁻¹ * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          ((w m i-b m i).derivative.eval t)^2) +
       (eig m) * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          ((w m i).eval t-c m (v t))^2) +
       (eig m)⁻¹ * (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          ((w m i-b m i).derivative.eval t-g m i t)^2))
    have hcut (x : Fin (I.slabCount+1)) : I.cut x ∈ Icc 0 T.val := by
      constructor
      · rw [← I.cut_zero]
        exact I.cut_strictMono.monotone (Fin.zero_le _)
      · rw [← I.cut_last]
        exact I.cut_strictMono.monotone (Fin.le_last _)
    have hvMem (i : Fin I.slabCount) :
        MemLp v 2 (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))) :=
      heatSpectral_continuousOn_memLp_Ioo_internal
        (hc.mono (Icc_subset_Icc (hcut i.castSucc).1 (hcut i.succ).2))
    have hpMem (i : Fin I.slabCount) (P : PolynomialModule ℝ E) :
        MemLp (fun t => PolynomialModule.eval t P) 2
          (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))) :=
      heatSpectral_continuousOn_memLp_Ioo_internal
        (heatTemporalPolynomial_eval_continuous_internal P).continuousOn
    have hbase (i : Fin I.slabCount) : energy i = ∑ m, scalarEnergy m i := by
      dsimp only [energy,scalarEnergy]
      rw [heatSpectral_integralCoordinates_internal c eig (fun x => ‖x‖^2) hnorm
        (fun t => v t-PolynomialModule.eval t (B i)) ((hvMem i).sub (hpMem i (B i))),
        (htime _ _ (G i)).2.2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [hg]
    have hcell (i : Fin I.slabCount) :
        ((∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
            ‖PolynomialModule.eval t (W i-B i)‖^2) +
         (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
            ‖(innerSL ℝ (J (PolynomialModule.eval t
              (heatPolynomialModuleDerivativeInternal (W i-B i))))).comp J‖^2) +
         (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
            ‖PolynomialModule.eval t (W i)-v t‖^2) +
         (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
            ‖(innerSL ℝ (J (PolynomialModule.eval t
              (heatPolynomialModuleDerivativeInternal (W i-B i))-G i t))).comp J‖^2)) =
          ∑ m, scalarLift m i := by
      rw [heatSpectral_integralCoordinates_internal c eig (fun x => ‖x‖^2) hnorm
        (fun t => PolynomialModule.eval t (W i-B i)) (hpMem i (W i-B i)),
        heatSpectral_integralCoordinates_internal c (fun m => (eig m)⁻¹)
          (fun x => ‖(innerSL ℝ (J x)).comp J‖^2) hdual
          (fun t => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i-B i)))
          (hpMem i (heatPolynomialModuleDerivativeInternal (W i-B i))),
        heatSpectral_integralCoordinates_internal c eig (fun x => ‖x‖^2) hnorm
          (fun t => PolynomialModule.eval t (W i)-v t) ((hpMem i (W i)).sub (hvMem i)),
        heatSpectral_integralCoordinates_internal c (fun m => (eig m)⁻¹)
          (fun x => ‖(innerSL ℝ (J x)).comp J‖^2) hdual
          (fun t => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i-B i))-G i t)
          ((hpMem i (heatPolynomialModuleDerivativeInternal (W i-B i))).sub (Lp.memLp (G i)))]
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      dsimp only [scalarLift]
      have e1 : (fun t => c m (PolynomialModule.eval t (W i-B i))) =
          (fun t => (w m i-b m i).eval t) := by
        funext t
        rw [map_sub,map_sub,hwe,Polynomial.eval_sub,hbe]
      have e2 : (fun t => c m (PolynomialModule.eval t
          (heatPolynomialModuleDerivativeInternal (W i-B i)))) =
          (fun t => (w m i-b m i).derivative.eval t) := funext (fun t => (hde m i t).symm)
      have e3 : (fun t => c m (PolynomialModule.eval t (W i)-v t)) =
          (fun t => (w m i).eval t-c m (v t)) := by
        funext t
        rw [map_sub,hwe]
      have e4 : (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          (c m (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i-B i))-G i t))^2) =
          ∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
            ((w m i-b m i).derivative.eval t-g m i t)^2 := by
        apply integral_congr_ae
        filter_upwards [hgAE m i] with t ht
        rw [map_sub,← hde,ht]
      rw [e4]
      simp_rw [congrFun e1,congrFun e2,congrFun e3]
    have hbound (m : Fin N) :
        (∑ i, scalarLift m i) ≤
          200*(1+Cg.val^2)*((∑ i, scalarEnergy m i)+penalty m) := by
      have h := (hmodes m).2.2.2.2.2.2
      have convertInterval (i : Fin I.slabCount) (f : ℝ → ℝ) :
          (∫ t in I.cut i.castSucc..I.cut i.succ, f t) =
            ∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ), f t := by
        rw [intervalIntegral.integral_of_le (I.cut_strictMono i.castSucc_lt_succ).le,
          integral_Ioc_eq_integral_Ioo]
      simpa only [scalarLift,scalarEnergy,penalty,b,sL,sR,bL,bR,
        convertInterval] using h
    change (∑ i, _) ≤ 200*(1+Cg.val^2)*((∑ i, energy i)+∑ m,penalty m)
    simp_rw [hcell,hbase]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ m, 200*(1+Cg.val^2)*((∑ i, scalarEnergy m i)+penalty m) :=
        Finset.sum_le_sum (fun m _ => hbound m)
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_comm]

end SpaceTimeOptimality.Optimality
