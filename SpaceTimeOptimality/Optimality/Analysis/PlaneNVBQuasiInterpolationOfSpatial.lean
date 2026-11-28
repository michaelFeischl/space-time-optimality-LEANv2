module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkedRadauStages
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRadauQuasiInterpolationEnergy

/-! Space-time quasi-interpolation from marked spatial Scott–Zhang maps, with
a bound independent of the temporal degree in the Radau companion paper, Lemma 3.1. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- A fixed family of marked spatial interpolants yields the complete
space-time bounds and joint reproduction asserted in planar Lemma 3.1. -/
theorem planeNVB_quasiInterpolation_of_markedSpatial
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) (C : ℝ) (hC : 0<C)
    (spatial : ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a, M.HasMarkedSpatialInterpolation p C)
    {T : {t : ℝ // 0<t}} (j : ℕ) (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) :
  let I := Q.time
  let V := SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω
  let E := Lp V 2 (volume.restrict (Ioo 0 T.val))
  let Cell := Σ i : Fin I.slabCount, Fin (Q.spatial i).val.leafNodes.length
  let red := planeNVBReducedSpatialInternal I Q.spatial
  let cell := fun b : Cell =>
    (a.nodeTriangle ((Q.spatial b.1).val.leafNodes.get b.2)).triangle.closedInterior
  let outgoing := fun b : Cell =>
    (a.nodeTriangle ((red b.1).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I Q.spatial b.1 b.2))).triangle.closedInterior
  let coeff := fun (v : E) (i : Fin I.slabCount) =>
    (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal (j+1)
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
      (((Lp.memLp v).mono_measure (heatTimeSlabMeasure_le_global_internal T I i)).toLp v)).choose
  let projected := fun (v : E) (i : Fin I.slabCount) (t : ℝ) =>
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs (j+1) (coeff v i))
  let same := fun (b : Cell) (v w : ℝ → V) =>
    ∀ᵐ t ∂volume.restrict (I.slab b.1),
      (Q.spatial b.1).cellL2RestrictionInternal _ (List.get_mem _ b.2) (v t).value.val =
      (Q.spatial b.1).cellL2RestrictionInternal _ (List.get_mem _ b.2) (w t).value.val
  ∀ marked : Finset Cell, ∃ J : E →L[ℝ] Q.radauOrdinaryTestSpaceInternal p ⟨j+2, by omega⟩,
    (∀ v w : E, coeff v = coeff w → J v = J w) ∧
    (∀ v : E,
      Real.sqrt (∑ i, ∫ t in I.slab i, ((red i).fullInvDiameterMassNormInternal
        ((projected v i t).value.val - ((J v).val t).value.val))^2) +
        ‖(J v).val‖ ≤ (2*C)*‖v‖) ∧
    (∀ v : E, (∀ b ∈ marked,
      same b v (projected v b.1) ∧
      (∀ l, heatCellwiseDegreeLE ⟨2, Nat.zero_lt_succ 1⟩ Ω p (cell b) (coeff v b.1 l)) ∧
      heatCellwiseDegreeLE ⟨2, Nat.zero_lt_succ 1⟩ Ω p (outgoing b)
        (projected v b.1 (I.cut b.1.succ))) →
      ∀ b ∈ marked, same b (J v).val v) := by
  classical
  intro I V E Cell red cell outgoing coeff projected same marked
  let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
  let S (i : Fin I.slabCount) := Finset.univ.filter fun n => (⟨i,n⟩ : Cell) ∈ marked
  obtain ⟨A,bounds,reproduce⟩ := Q.exists_markedRadauStages p k C spatial S
  let L := Q.spatialRadauInterpolant p k A
  have energy (v : E) := Q.spatialRadauInterpolant_energy p j C hC.le A bounds v
  let J := L.mkContinuous (2*C) (fun v => (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (energy v))
  refine ⟨J,?_,energy,?_⟩
  · intro u v eq
    apply (Q.ordinaryRadauStageEquiv p k).injective
    funext i l
    apply Subtype.ext
    change PolynomialModule.eval _ (Q.radauOrdinaryFamilyEquivInternal p k (L u) i).val =
      PolynomialModule.eval _ (Q.radauOrdinaryFamilyEquivInternal p k (L v) i).val
    rw [Q.spatialRadauInterpolant_stage,Q.spatialRadauInterpolant_stage]
    exact congrArg (fun c => (A i l (PolynomialModule.eval _ (heatTemporalPolynomial_ofCoeffs (j+1) c))).val)
      (congrFun eq i)
  intro v good b hb
  let i := b.1
  let R := Q.radauOrdinaryFamilyEquivInternal p k (L v)
  let F := heatTemporalPolynomial_ofCoeffs (j+1) (coeff v i)
  let K := (Q.spatial i).cellL2RestrictionInternal _ (List.get_mem _ b.2)
  let Vmap := K.comp (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
  have eqNorm (l : Fin (j+2)) :
      Vmap (PolynomialModule.eval (I.rightRadauNode i j l) (R i).val) =
      Vmap (PolynomialModule.eval (I.rightRadauNode i j l) F) := by
    rw [show PolynomialModule.eval (I.rightRadauNode i j l) (R i).val =
      (A i l (projected v i (I.rightRadauNode i j l))).val from Q.spatialRadauInterpolant_stage p k A v i l]
    apply reproduce i l _ _ b.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
    intro n hn
    have mem : (⟨i,n⟩ : Cell) ∈ marked := (Finset.mem_filter.mp hn).2
    have hl := good ⟨i,n⟩ mem
    change heatCellwiseDegreeLE ⟨2,Nat.zero_lt_succ 1⟩ Ω p (if l=Fin.last (j+1) then outgoing ⟨i,n⟩ else cell ⟨i,n⟩)
      (projected v i (I.rightRadauNode i j l))
    by_cases last : l=Fin.last (j+1)
    · subst l
      rw [I.rightRadauNode_last]
      simpa only [eq_self,ite_true] using hl.2.2
    · rw [ite_eq_right last]
      let K' := cell ⟨i,n⟩
      let D := heatCellwiseFESubmoduleInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω p (fun _ : Unit => K')
      have hmem (l) : coeff v i l ∈ D :=
        (mem_heatCellwiseFESubmodule_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω p (fun _ : Unit => K') _).2
          (fun _ => hl.2.1 l)
      have projMem : projected v i (I.rightRadauNode i j l) ∈ D := by
        rw [show projected v i (I.rightRadauNode i j l) = _ from heatTemporalPolynomial_ofCoeffs_eval (j+1)
          (coeff v i) (I.rightRadauNode i j l)]
        exact D.sum_mem fun q _ => D.smul_mem _ (hmem q)
      exact ((mem_heatCellwiseFESubmodule_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω p (fun _ : Unit => K') _).1 projMem) ()
  have samePoly : PolynomialModule.map ℝ Vmap.toLinearMap (R i).val = PolynomialModule.map ℝ Vmap.toLinearMap F := by
    apply heatPolynomialModule_eq_of_fin_nodes_internal (I.rightRadauNode i j) (I.rightRadauNode_injective i j)
    · intro m hm
      change Vmap ((R i).val.coeff m)=0
      have deg : j+1<m := by omega
      exact (congrArg Vmap ((R i).property.1 m deg)).trans (map_zero Vmap)
    · intro m hm
      change Vmap (F.coeff m)=0
      simp only [F,heatTemporalPolynomial_ofCoeffs_coeff,dite_eq_right (show ¬ m<j+1+1 by omega),map_zero]
    · intro l
      let t := I.rightRadauNode i j l
      exact (PolynomialModule.eval_map ℝ Vmap.toLinearMap (R i).val t).trans
        ((eqNorm l).trans (PolynomialModule.eval_map ℝ Vmap.toLinearMap F t).symm)
  have point (t : ℝ) : Vmap (PolynomialModule.eval t (R i).val)=Vmap (projected v i t) := by
    exact (PolynomialModule.eval_map ℝ Vmap.toLinearMap (R i).val t).symm.trans
      ((congrArg (PolynomialModule.eval t) samePoly).trans (PolynomialModule.eval_map ℝ Vmap.toLinearMap F t))
  have rep := (Q.radauOrdinary_polynomial_existsUnique_internal p k (L v) i).choose_spec.1
  filter_upwards [rep,(good b hb).1] with t ht hz
  exact (congrArg Vmap ht).trans ((point t).trans hz.symm)

end SpaceTimeOptimality.Optimality
