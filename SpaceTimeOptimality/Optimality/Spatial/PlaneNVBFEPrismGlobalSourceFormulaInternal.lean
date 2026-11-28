module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSourceFormulaInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTemporalProjectionRestrictionInternal

/-! The full physical per-prism source formula with the original global-load temporal remainder. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- All projected polynomials are fully characterized internally. The data term
is the actual cell restriction of the original globally projected load remainder. -/
theorem plane_nvb_fe_prism_spatial_indicator_global_source_formula_internal
    {Ω : TopologicalSpace.Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin (M i).val.leafNodes.length) :
    let N := M i
    let C := (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior
    let Z := Lp ℝ 2 (volume.restrict C)
    let L : PolynomialModule ℝ Z → Lp Z 2 (volume.restrict (I.slab i)) :=
      heatPolynomialModule_evalLp_Ioc_internal (E := Z)
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    let R : Lp Z 2 (volume.restrict (I.slab i)) :=
      planeNVBFECellResidualTimeInternal I N p B.val f i n
    let hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    let fI := ((Lp.memLp f).mono_measure hμ).toLp f
    let A : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω →L[ℝ] Z :=
      N.cellL2RestrictionInternal (N.val.leafNodes.get n) (List.get_mem _ n)
    let LG : PolynomialModule ℝ (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) →
        Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (I.slab i)) :=
      heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
        (I.cut_strictMono i.castSucc_lt_succ)
    let h := (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
    let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
    let α := (I.cut i.succ-I.cut i.castSucc)/((k.val:ℝ)+1)^2
    let U := PolynomialModule.eval (I.cut i.succ) B.val
    ∃ P : PolynomialModule ℝ Z,
    ∃ G : PolynomialModule ℝ (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
      (∀ m,k.val<m → P.coeff m=0) ∧ (∀ m,k.val<m → G.coeff m=0) ∧
      (∀ S : PolynomialModule ℝ Z,
        ((∀ m,k.val<m → S.coeff m=0) ∧
          (∀ U : PolynomialModule ℝ Z, (∀ m,k.val<m → U.coeff m=0) →
            ⟪R-L S,L U⟫_ℝ=0)) ↔ S=P) ∧
      (∀ S : PolynomialModule ℝ (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
        ((∀ m,k.val<m → S.coeff m=0) ∧
          (∀ U : PolynomialModule ℝ (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
            (∀ m,k.val<m → U.coeff m=0) → ⟪fI-LG S,LG U⟫_ℝ=0)) ↔ S=G) ∧
      R-L P=A.compLp (fI-LG G) ∧
      (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val =
        h^2*‖R‖^2 +
        (∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
          h*‖planeNVBFEFacetJumpTimeInternal I N p B.val i ⟨n,l,t⟩‖^2) +
        α*((H^2-h^2)*‖PolynomialModule.eval (I.cut i.succ) P‖^2 +
          ∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
            (H-h)*‖N.facetFluxJumpInternal p n l t U‖^2) +
        (H^2-h^2)*‖A.compLp (fI-LG G)‖^2 := by
  intro N C Z L R hμ fI A LG h H α U
  have hl := plane_nvb_fe_prism_spatial_indicator_source_formula_internal I M p k i B f n
  change ∃ P Q : PolynomialModule ℝ Z, _ at hl
  obtain ⟨P,Q,hP,hQ,hp,hq,hrem,hs⟩ := hl
  have hc := planeNVBTemporalProjection_cellRestriction_exists_internal I N i n f k.val
  change ∃ G : PolynomialModule ℝ (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
    ∃ Q' : PolynomialModule ℝ Z, _ at hc
  obtain ⟨G,Q',hg,hq',hmap,heval,hrem',hfI,hfcell⟩ := hc
  have he : Q'=Q := (hq Q').mp ((hq' Q').mpr rfl)
  change A.compLp (fI-LG G)=A.compLp fI-L Q' at hrem'
  have hd : A.compLp (fI-LG G)=A.compLp fI-L Q :=
    hrem'.trans (congrArg (fun q : PolynomialModule ℝ Z => A.compLp fI-L q) he)
  have hG : ∀ m,k.val<m → G.coeff m=0 := ((hg G).mpr rfl).1
  refine ⟨P,G,hP,hG,hp,hg,hrem.trans hd.symm,?_⟩
  let K := h^2*‖R‖^2 +
    (∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
      h*‖planeNVBFEFacetJumpTimeInternal I N p B.val i ⟨n,l,t⟩‖^2) +
    α*((H^2-h^2)*‖PolynomialModule.eval (I.cut i.succ) P‖^2 +
      ∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
        (H-h)*‖N.facetFluxJumpInternal p n l t U‖^2)
  change (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val =
    K+(H^2-h^2)*‖A.compLp fI-L Q‖^2 at hs
  change (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val =
    K+(H^2-h^2)*‖A.compLp (fI-LG G)‖^2
  exact hs.trans (congrArg (fun z : Lp Z 2 (volume.restrict (I.slab i)) =>
    K+(H^2-h^2)*‖z‖^2) hd.symm)

end SpaceTimeOptimality.Optimality
