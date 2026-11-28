module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTemporalSpectralLiftInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpectralDualNormComparisonInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralPenaltyPracticalBoundInternal

/-! Actual planar temporal lift with full physical base energies and literal norm penalties. -/
public section
open Set MeasureTheory TopologicalSpace Polynomial
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

/-- The actual common-mesh temporal lift with modal data eliminated internally.
The bound uses the same fine field, full physical pivot energies, and literal
initial/adjacent penalties of its common moment polynomials. -/
theorem planeNVB_temporalPhysicalLift_internal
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
            let energy := fun i =>
              (∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
                ‖(v t - PolynomialModule.eval t (B i)).val‖^2) +
              ∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
                ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
                  (G i t).val.value.val‖^2
            let practical :=
              I.slabLength ⟨0,I.slabCount_pos⟩ *
                ‖v 0 - PolynomialModule.eval 0 (B ⟨0,I.slabCount_pos⟩)‖^2 +
              ∑ i : Fin I.slabCount,
                if hi : i.val+1 < I.slabCount then
                  min (I.slabLength i) (I.slabLength ⟨i.val+1,hi⟩) *
                    ‖PolynomialModule.eval (I.cut i.succ) (B i) -
                      PolynomialModule.eval (I.cut i.succ) (B ⟨i.val+1,hi⟩)‖^2
                else 0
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
                ((∑ i, energy i) + practical) := by
  classical
  obtain ⟨R,hh,hcount,hinc,hspectral⟩ := planeNVB_temporalSpectralLift_internal F M
  refine ⟨R,hh,hcount,hinc,?_⟩
  intro p S
  let J := (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp S.subtypeL
  obtain ⟨eig,φ,hpos,hrec,hcoord,hnorm,hmass,hdual,hfine⟩ := hspectral p
  intro Cstb hs j x hx f solve P vF
  obtain ⟨U,v,hmap,hdegree,hvcont,hvclosed,hvcanonical,hvzero,hcoarse⟩ :=
    hfine Cstb hs j x hx f
  refine ⟨U,v,hmap,hdegree,hvcont,hvclosed,hvcanonical,hvzero,?_⟩
  intro I Cg hgrad
  obtain ⟨u,B,G,W,hm,hG,hd,ha,hz,hbound⟩ := hcoarse I Cg hgrad
  refine ⟨u,B,G,W,?_⟩
  intro energy practical
  refine ⟨hm,hG,hd,ha,hz,?_⟩
  have henergy :
      (∑ i : Fin I.slabCount,
        ((∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          ‖(v t-PolynomialModule.eval t (B i)).val‖^2) +
         ∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),
          ‖(innerSL ℝ (J (G i t))).comp J‖^2)) ≤ ∑ i, energy i := by
    apply Finset.sum_le_sum
    intro i _
    exact add_le_add le_rfl
      (R.pivotIntegral_comparison_internal p Cstb hs
        (I.cut i.castSucc) (I.cut i.succ) (G i)).1
  have hpen := heatSpectral_penalty_practical_le_internal I eig (fun m => (hpos m).le)
    (fun m => (innerSL ℝ (J (φ m))).comp J) hnorm B (v 0)
  have hfactor : 0 ≤ 200 * (1+Cg.val^2) * max 1 (Cstb.val^2) := by positivity
  exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add henergy hpen) hfactor)

end SpaceTimeOptimality.Optimality
