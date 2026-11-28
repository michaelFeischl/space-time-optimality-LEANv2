module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBQuasiInterpolationOfSpatial
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedSpatialProof

/-! Uniform planar quasi-interpolation from the marked spatial construction
and the positive Radau quadrature of the assembled temporal polynomial. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality.Providers

/-- Discrete planar quasi-interpolation with simultaneous local reproduction on marked prisms. -/
theorem planeNVB_discreteQuasiInterpolation :
    ∀ (p : {q : ℕ // 1 ≤ q}) (σ : {s : ℝ // 1 ≤ s}),
  ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
    (∀ n : PlaneNVBNode r, let K := (a.nodeTriangle n).triangle.closedInterior
      Metric.diam K ^ 2 ≤ σ.val * volume.real K) → ∀ (j : ℕ) {T : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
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
        ‖(J v).val‖ ≤ C*‖v‖) ∧
    (∀ v : E, (∀ b ∈ marked,
      same b v (projected v b.1) ∧
      (∀ l, heatCellwiseDegreeLE ⟨2, Nat.zero_lt_succ 1⟩ Ω p (cell b) (coeff v b.1 l)) ∧
      heatCellwiseDegreeLE ⟨2, Nat.zero_lt_succ 1⟩ Ω p (outgoing b)
        (projected v b.1 (I.cut b.1.succ))) →
      ∀ b ∈ marked, same b (J v).val v) :=
by
  intro p σ
  obtain ⟨C,hC,family⟩ := exists_planar_marked_spatial_interpolation p σ.val (zero_lt_one.trans_le σ.property)
  refine ⟨2*C,mul_pos zero_lt_two hC,?_⟩
  intro Ω r a bounded shape j T Q
  have marked (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) : M.HasMarkedSpatialInterpolation p C :=
    family M (fun n => shape (M.val.leafNodes.get n))
  exact planeNVB_quasiInterpolation_of_markedSpatial p C hC marked j Q

end SpaceTimeOptimality.Optimality.Providers
