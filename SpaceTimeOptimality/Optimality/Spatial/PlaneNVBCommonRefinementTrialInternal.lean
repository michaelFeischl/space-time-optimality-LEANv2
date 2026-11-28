module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonRefinementFamilyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedTimeFELiftInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedTimeSolveInternal

/-! The actual selected planar Radau family in one common finite-element space. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- The common mesh precedes all polynomial degrees and data. The actual
canonical fine polynomials and their original continuous representative lift
together to its finite-element subtype, with their original initial value. -/
theorem planeNVB_commonRefinement_trial_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
          ∃ i, PlaneNVBTree.isInternalAt ((M i).val.refinement z.root) z.path) ∧
      R.val.cells.toFinset.card ≤ ∑ i, (M i).val.cells.toFinset.card ∧
      (∀ (p : {q : ℕ // 1 ≤ q}) i,
        planeNVBConformingFESubmoduleInternal p (M i) ≤
          planeNVBConformingFESubmoduleInternal p R) ∧
      ∀ (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
        (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))),
      let S := planeNVBConformingFESubmoduleInternal p R
      let solve := planeNVB_projectedTime_existsUnique_internal I M j p x hx f
      let P := solve.choose
      let vF := (heatPhysicalProjectedTime_continuousRepresentative_internal
        ⟨2,Nat.zero_lt_succ 1⟩ Ω I j
        (fun i => planeNVBConformingFESubmoduleInternal p (M i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal I M i)) x f P solve.choose_spec.1).choose
      ∃ U : Fin I.slabCount → PolynomialModule ℝ S,
      ∃ v : C(Icc (0 : ℝ) T.val,S),
        (∀ i, PolynomialModule.map ℝ S.subtype (U i) = P i) ∧
        (∀ i n, j+2 < n → (U i).coeff n = 0) ∧
        (∀ i t, t ∈ Icc (I.cut i.castSucc) (I.cut i.succ) →
          ∀ ht : t ∈ Icc 0 T.val, v ⟨t,ht⟩ = PolynomialModule.eval t (U i)) ∧
        (∀ t : Icc (0 : ℝ) T.val, (v t).val = vF t) ∧
        (v ⟨0,⟨le_rfl,T.property.le⟩⟩).val = x := by
  classical
  obtain ⟨R,hh,hcount,hinc⟩ := planeNVB_commonRefinement_exists_internal I.slabCount_pos M
  refine ⟨R,hh,hcount,hinc,?_⟩
  intro p j x hx f S solve P vF
  let U := fun i => PolynomialModule.map ℝ (Submodule.inclusion (hinc p i))
    (planeNVBProjectedTimeFELiftInternal I M j p x hx f i)
  have hmap (i : Fin I.slabCount) : PolynomialModule.map ℝ S.subtype (U i) = P i := by
    apply PolynomialModule.coeff_injective
    ext m
    rfl
  have heval (i : Fin I.slabCount) (t : ℝ) :
      (PolynomialModule.eval t (U i)).val = PolynomialModule.eval t (P i) := by
    rw [← hmap i]
    exact (PolynomialModule.eval_map ℝ S.subtype (U i) t).symm
  obtain ⟨trace,ht0,htrial⟩ := solve.choose_spec.1
  have hdegree (i : Fin I.slabCount) (n : ℕ) (hn : j+2 < n) : (U i).coeff n = 0 := by
    apply Subtype.ext
    change (P i).coeff n = 0
    exact (htrial i).1.1 n hn
  let pieces (i : Fin I.slabCount) : C(Icc (I.cut i.castSucc) (I.cut i.succ),S) :=
    ⟨fun t => PolynomialModule.eval t.val (U i),
      (heatTemporalPolynomial_eval_continuous_internal (U i)).comp continuous_subtype_val⟩
  have hmatch : ∀ i l : Fin I.slabCount, i.succ = l.castSucc →
      ∀ (hi : I.cut i.succ ∈ Icc (I.cut i.castSucc) (I.cut i.succ))
        (hl : I.cut l.castSucc ∈ Icc (I.cut l.castSucc) (I.cut l.succ)),
        pieces i ⟨I.cut i.succ,hi⟩ = pieces l ⟨I.cut l.castSucc,hl⟩ := by
    intro i l hil hi hl
    apply Subtype.ext
    change (PolynomialModule.eval (I.cut i.succ) (U i)).val =
      (PolynomialModule.eval (I.cut l.castSucc) (U l)).val
    rw [heval,heval]
    exact (htrial i).2.trans ((congrArg trace hil).trans (htrial l).1.2.1.symm)
  obtain ⟨v,hv,_⟩ := I.existsUnique_continuousMap_of_closedSlab_agree pieces hmatch
  have hclosed : ∀ i t, t ∈ Icc (I.cut i.castSucc) (I.cut i.succ) →
      ∀ ht : t ∈ Icc 0 T.val, v ⟨t,ht⟩ = PolynomialModule.eval t (U i) := hv
  have hcanonical : ∀ t : Icc (0 : ℝ) T.val, (v t).val = vF t := by
    let ambient : C(Icc (0 : ℝ) T.val,SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :=
      ⟨fun t => (v t).val,continuous_subtype_val.comp v.continuous⟩
    let cont := heatPhysicalProjectedTime_continuousRepresentative_internal
      ⟨2,Nat.zero_lt_succ 1⟩ Ω I j _ _ x f P solve.choose_spec.1
    have he : ambient = cont.choose := cont.choose_spec.2 ambient (by
      intro i t hi ht
      change (v ⟨t,ht⟩).val = PolynomialModule.eval t (P i)
      rw [hclosed i t hi ht,heval])
    intro t
    exact congrArg (fun z : C(Icc (0 : ℝ) T.val,SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) => z t) he
  have hzero : PolynomialModule.eval 0 (P ⟨0,I.slabCount_pos⟩) = x := by
    have h := (htrial ⟨0,I.slabCount_pos⟩).1.2.1
    have hleft : I.cut (⟨0,I.slabCount_pos⟩ : Fin I.slabCount).castSucc = 0 := I.cut_zero
    rw [hleft] at h
    exact h.trans ht0
  refine ⟨U,v,hmap,hdegree,hclosed,hcanonical,?_⟩
  have hfirst : (0 : ℝ) ∈ Icc (I.cut (⟨0,I.slabCount_pos⟩ : Fin I.slabCount).castSucc)
      (I.cut (⟨0,I.slabCount_pos⟩ : Fin I.slabCount).succ) := by
    have hleft : I.cut (⟨0,I.slabCount_pos⟩ : Fin I.slabCount).castSucc = 0 := I.cut_zero
    rw [hleft]
    have hlt := I.cut_strictMono (⟨0,I.slabCount_pos⟩ : Fin I.slabCount).castSucc_lt_succ
    rw [hleft] at hlt
    exact ⟨le_rfl,hlt.le⟩
  rw [hclosed ⟨0,I.slabCount_pos⟩ 0 hfirst,heval,hzero]

end SpaceTimeOptimality.Optimality
