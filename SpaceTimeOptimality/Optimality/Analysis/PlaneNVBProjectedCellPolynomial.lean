module

public import SpaceTimeOptimality.Optimality.Analytic.HeatProjectedPolynomialRestriction
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2RestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous
public import SpaceTimeOptimality.Optimality.Analytic.HeatCellwiseDegreeLE

/-! The tensor polynomial condition on a marked prism in the Radau companion paper, Lemma 3.1. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The paper's local tensor polynomial condition is equivalent to reproduction by
the time projection on the cell and a spatial degree bound on every projected
coefficient. No pointwise time values of the original Bochner datum are needed. -/
theorem PlaneNVBMeshV2.prismPolynomial_iff_projected
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (node : PlaneNVBNode r) (hn : node ∈ M.val.leafNodes)
    (I : TimePartition T) (i : Fin I.slabCount) (m : ℕ) (p : {q : ℕ // 1 ≤ q})
    (v : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let K := (a.nodeTriangle node).triangle.closedInterior
    let R := M.cellL2RestrictionInternal node hn
    let E := (a.nodeTriangle node).searchPolynomialMapInternal p.val
    let f := ((Lp.memLp v).mono_measure (heatTimeSlabMeasure_le_global_internal T I i)).toLp v
    let c := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal m
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ) f).choose
    (∃ q : Fin (m+1) → MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val,
      (fun t => R (v t).value.val) =ᵐ[volume.restrict (I.slab i)]
        fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs m (fun l => E (q l)))) ↔
    ((fun t => R (v t).value.val) =ᵐ[volume.restrict (I.slab i)] fun t =>
      R (PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs m c)).value.val) ∧
      ∀ l, heatCellwiseDegreeLE ⟨2,Nat.zero_lt_succ 1⟩ Ω p K (c l) := by
  intro K R E f c
  let L := R.comp (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
  have μ : (volume.restrict (Ω : Set NVBPlane)).restrict K = volume.restrict K := by
    apply le_antisymm (Measure.restrict_mono_measure Measure.restrict_le_self K)
    calc
      _ = (volume.restrict K).restrict K := (Measure.restrict_restrict_of_subset Subset.rfl).symm
      _ ≤ _ := Measure.restrict_mono_measure (M.leaf_volume_restrict_le_domain_internal node hn) K
  have cellwise (u : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
      heatCellwiseDegreeLE ⟨2,Nat.zero_lt_succ 1⟩ Ω p K u ↔ ∃ q, L u = E q := by
    have hr := M.cellL2Restriction_ae_internal node hn u.value.val
    unfold heatCellwiseDegreeLE
    rw [μ]
    constructor
    · rintro ⟨q, hq, agree⟩
      let z : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val :=
        ⟨q,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq⟩
      refine ⟨z,Lp.ext ?_⟩
      filter_upwards [hr,agree,(a.nodeTriangle node).searchPolynomialMap_ae_internal p.val z] with x hrx hx hz
      exact hrx.trans (hx.trans hz.symm)
    · rintro ⟨q,hq⟩
      refine ⟨q.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property,?_⟩
      have eq : R u.value.val = E q := hq
      rw [eq] at hr
      exact hr.symm.trans ((a.nodeTriangle node).searchPolynomialMap_ae_internal p.val q)
  constructor
  · rintro ⟨q,hq⟩
    have openEq : (fun t => L (f t)) =ᵐ[volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))]
        fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs m (fun l => E (q l))) := by
      have h := ((Lp.memLp v).mono_measure (heatTimeSlabMeasure_le_global_internal T I i)).coeFn_toLp
      rw [TimePartition.slab, ← restrict_Ioo_eq_restrict_Ioc] at hq
      filter_upwards [h,hq] with t he eq
      exact (congrArg L he).trans eq
    have coeff (l) : L (c l) = E (q l) :=
      heatProjectedPolynomial_restrict_coefficients_of_ae_eq m (I.cut_strictMono i.castSucc_lt_succ)
        f L _ openEq l
    refine ⟨?_,fun l => (cellwise _).2 ⟨q l,coeff l⟩⟩
    filter_upwards [hq] with t eq
    exact eq.trans (heatProjectedPolynomial_restrict_of_ae_eq m
      (I.cut_strictMono i.castSucc_lt_succ) f L _ openEq t).symm
  · rintro ⟨reproduced, degree⟩
    choose q hq using fun l => (cellwise _).1 (degree l)
    refine ⟨q,?_⟩
    filter_upwards [reproduced] with t ht
    apply ht.trans
    change L (PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs m c)) = _
    simp only [heatTemporalPolynomial_ofCoeffs_eval,map_sum,map_smul,hq]

end SpaceTimeOptimality.Optimality
