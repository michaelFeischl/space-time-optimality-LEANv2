module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonRefinementTrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralHilbertLiftInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTemporalSpectralLiftEnergyInternal

/-! The actual planar spectral lift with full physical pivot-dual energies. -/
public section
open Set MeasureTheory TopologicalSpace Polynomial
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

/-- One actual common mesh and common spectral basis lift the original selected
fine Radau field on every graded coarse partition, with full physical energies. -/
theorem planeNVB_temporalSpectralLift_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (F : TimePartition T) (M : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
          ∃ q, PlaneNVBTree.isInternalAt ((M q).val.refinement z.root) z.path) ∧
      R.val.cells.toFinset.card ≤ ∑ q, (M q).val.cells.toFinset.card ∧
      (∀ (p : {q : ℕ // 1 ≤ q}) q,
        planeNVBConformingFESubmoduleInternal p (M q) ≤
          planeNVBConformingFESubmoduleInternal p R) ∧
      ∀ p : {q : ℕ // 1 ≤ q},
      let S := planeNVBConformingFESubmoduleInternal p R
      let N := Module.finrank ℝ S
      let J := (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp S.subtypeL
      ∃ (eig : Fin N → ℝ) (φ : Fin N → S),
        let c := fun m => (innerSL ℝ (J (φ m))).comp J
        (∀ m, 0 < eig m) ∧
        (∀ z : S, (∑ m, c m z • φ m) = z) ∧
        (∀ d : Fin N → ℝ, ∀ m, c m (∑ h, d h • φ h) = d m) ∧
        (∀ z : S, ‖z‖^2 = ∑ m, eig m * (c m z)^2) ∧
        (∀ z : S, ‖J z‖^2 = ∑ m, (c m z)^2) ∧
        (∀ z : S, ‖(innerSL ℝ (J z)).comp J‖^2 =
          ∑ m, (eig m)⁻¹ * (c m z)^2) ∧
        ∀ (Cstb : {c : ℝ // 0 < c})
          (hs : R.FullMassProjectorStabilityAtInternal p Cstb)
          (j : ℕ) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
          (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,F.slabCount_pos⟩))
          (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
            (volume.restrict (Ioo 0 T.val))),
        let solve := planeNVB_projectedTime_existsUnique_internal F M j p x hx f
        let P := solve.choose
        let vF := (heatPhysicalProjectedTime_continuousRepresentative_internal
          ⟨2,Nat.zero_lt_succ 1⟩ Ω F j
          (fun q => planeNVBConformingFESubmoduleInternal p (M q))
          (fun q => planeNVBConformingFESubmoduleInternal p
            (planeNVBReducedSpatialInternal F M q)) x f P solve.choose_spec.1).choose
        ∃ U : Fin F.slabCount → PolynomialModule ℝ S,
        ∃ v : ℝ → S,
          (∀ q, PolynomialModule.map ℝ S.subtype (U q) = P q) ∧
          (∀ q n, j+2 < n → (U q).coeff n = 0) ∧
          ContinuousOn v (Icc 0 T.val) ∧
          (∀ q t, t ∈ Icc (F.cut q.castSucc) (F.cut q.succ) →
            v t = PolynomialModule.eval t (U q)) ∧
          (∀ t : Icc (0 : ℝ) T.val, (v t.val).val = vF t) ∧
          (v 0).val = x ∧
          ∀ (I : TimePartition T) (Cg : {c : ℝ // 1 ≤ c}) (hgrad : I.IsForwardGraded Cg),
          ∃ u : (i : Fin I.slabCount) → Lp S 2 (volume.restrict (I.slab i)),
          ∃ B : Fin I.slabCount → PolynomialModule ℝ S,
          ∃ G : (i : Fin I.slabCount) → Lp S 2
            (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
          ∃ W : Fin I.slabCount → PolynomialModule ℝ S,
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
              ∑ z : Fin (I.slabCount+1),
                if 1 ≤ (eig m)*sL z ∧ 1 ≤ (eig m)*sR z then
                  (eig m) * min (sL z) (sR z) * (bL m z - bR m z)^2 else 0
            let energy := fun i =>
              (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
                ‖(v t - PolynomialModule.eval t (B i)).val‖^2) +
              ∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
                ‖(innerSL ℝ (J (G i t))).comp J‖^2
            (∀ i, ⇑(u i) =ᵐ[volume.restrict (I.slab i)] v ∧
              IsHeatTimeMomentOnInternal (I.cut i.castSucc) (I.cut i.succ)
                (I.cut_strictMono i.castSucc_lt_succ) (j+2) (u i) (B i)) ∧
            (∀ i q, ∀ᵐ t ∂volume.restrict
              (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
              G i t = PolynomialModule.eval t
                (heatPolynomialModuleDerivativeInternal (U q-B i))) ∧
            (∀ i n, j+2 < n → (W i).coeff n = 0) ∧
            (∀ i l, i.succ = l.castSucc →
              PolynomialModule.eval (I.cut i.succ) (W i) =
                PolynomialModule.eval (I.cut l.castSucc) (W l)) ∧
            (PolynomialModule.eval 0 (W ⟨0,I.slabCount_pos⟩)).val = x ∧
            (∑ i,
              ((∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
                  ‖(PolynomialModule.eval t (W i-B i)).val‖^2) +
               (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
                  ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
                    (PolynomialModule.eval t
                      (heatPolynomialModuleDerivativeInternal (W i-B i))).val.value.val‖^2) +
               (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
                  ‖(PolynomialModule.eval t (W i)-v t).val‖^2) +
               (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
                  ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
                    (PolynomialModule.eval t
                      (heatPolynomialModuleDerivativeInternal (W i-B i))-G i t).val.value.val‖^2))) ≤
              200 * (1+Cg.val^2) * max 1 (Cstb.val^2) *
                ((∑ i, energy i) + ∑ m, penalty m) := by
  classical
  obtain ⟨R,hh,hcount,hinc,hfine⟩ := planeNVB_commonRefinement_trial_internal F M
  refine ⟨R,hh,hcount,hinc,?_⟩
  intro p S N J
  letI : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p R
  have hinj : Function.Injective J :=
    (spatialH10ValueContinuousInternal_injective ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp Subtype.val_injective
  obtain ⟨eig,φ,hpos,hrec,hcoord,hnorm,hmass,hdual,hlift⟩ :=
    heatSpectral_hilbertLift_internal J hinj
  refine ⟨eig,φ,hpos,hrec,hcoord,hnorm,hmass,hdual,?_⟩
  intro Cstb hs j x hx f solve P vF
  obtain ⟨U,vC,hmap,hdegree,hclosed,hcanonical,hzero⟩ := hfine p j x hx f
  let v : ℝ → S := fun t => vC (projIcc 0 T.val T.property.le t)
  have hvcont : ContinuousOn v (Icc 0 T.val) :=
    (vC.continuous.comp continuous_projIcc).continuousOn
  have hvclosed (q : Fin F.slabCount) (t : ℝ)
      (ht : t ∈ Icc (F.cut q.castSucc) (F.cut q.succ)) :
      v t = PolynomialModule.eval t (U q) := by
    have hglobal : t ∈ Icc (0 : ℝ) T.val := by
      constructor
      · have hleft : 0 ≤ F.cut q.castSucc := by
          rw [← F.cut_zero]
          exact F.cut_strictMono.monotone (Fin.zero_le _)
        exact hleft.trans ht.1
      · have hright : F.cut q.succ ≤ T.val := by
          rw [← F.cut_last]
          exact F.cut_strictMono.monotone (Fin.le_last _)
        exact ht.2.trans hright
    dsimp only [v]
    rw [projIcc_of_mem _ hglobal]
    exact hclosed q t ht hglobal
  have hvcanonical (t : Icc (0 : ℝ) T.val) : (v t.val).val = vF t := by
    dsimp only [v]
    rw [projIcc_of_mem _ t.property]
    exact hcanonical t
  have hvzero : (v 0).val = x := by
    dsimp only [v]
    rw [projIcc_of_mem _ (show (0 : ℝ) ∈ Icc 0 T.val from ⟨le_rfl,T.property.le⟩)]
    exact hzero
  refine ⟨U,v,hmap,hdegree,hvcont,hvclosed,hvcanonical,hvzero,?_⟩
  intro I Cg hgrad
  obtain ⟨u,B,G,W,hm,hG,hd,ha,hz,hbound⟩ :=
    hlift F U v hvcont hvclosed I Cg hgrad (j+2) (by omega)
  refine ⟨u,B,G,W,hm,hG,hd,ha,?_,?_⟩
  · exact (congrArg Subtype.val hz).trans hvzero
  · have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      R.spectralLift_physicalEnergy_le_internal p Cstb hs
        (I.cut i.castSucc) (I.cut i.succ) (W i-B i) (W i) v (G i))
    rw [← Finset.mul_sum] at hsum
    have h := hsum.trans (mul_le_mul_of_nonneg_left hbound
      (le_trans zero_le_one (le_max_left 1 (Cstb.val^2))))
    have swap (A B C : ℝ) : A*(B*C)=B*A*C := by ring
    exact h.trans_eq (swap _ _ _)

end SpaceTimeOptimality.Optimality
