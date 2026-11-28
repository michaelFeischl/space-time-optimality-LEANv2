module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellResidualEfficiencyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetPatchSummationInternal

/-! Fixed-time sum of the actual planar cell and directed-face residuals. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Actual disjoint open leaf interiors charge a nonnegative domain density
at most once, including the physical closed-cell boundary-null convention. -/
theorem PlaneNVBMeshV2.cellIntegral_sum_le_domain_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (φ : NVBPlane → ℝ)
    (hφ : Integrable φ (volume.restrict (Ω : Set NVBPlane)))
    (hφ0 : 0 ≤ᵐ[volume.restrict (Ω : Set NVBPlane)] φ) :
    let C (n : Fin M.val.leafNodes.length) :=
      (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
    (∑ n : Fin M.val.leafNodes.length,
      ∫ x in C n, φ x ∂volume.restrict (Ω : Set NVBPlane)) ≤
      ∫ x, φ x ∂volume.restrict (Ω : Set NVBPlane) := by
  intro C
  let η := volume.restrict (Ω : Set NVBPlane)
  let U n := interior (C n)
  have hU n : U n =ᵐ[η] C n := by
    have hc : Convex ℝ (C n) := by
      unfold C
      rw [← Affine.Simplex.convexHull_eq_closedInterior]
      exact convex_convexHull _ _
    exact (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hd : Pairwise fun n m => Disjoint (U n) (U m) := by
    intro n m hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn (M.cell_containers_eq_internal (C n ∩ C m)
      ⟨x, by rw [interior_inter]; exact ⟨hx, hy⟩⟩ n m
      inter_subset_left inter_subset_right)
  have hsub n : U n ⊆ (Ω : Set NVBPlane) :=
    (M.cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ n)).2
  have hsum : (∑ n : Fin M.val.leafNodes.length,
      ∫ x in U n, φ x ∂η) =
      ∫ x in ⋃ n, U n, φ x ∂η := by
    rw [integral_iUnion_fintype (s:=U) (fun _ => isOpen_interior.measurableSet)
      hd (fun _ => hφ.integrableOn)]
  have he n : (∫ x in C n, φ x ∂η) = ∫ x in U n, φ x ∂η :=
    setIntegral_congr_set (hU n).symm
  calc
    _ = ∑ n : Fin M.val.leafNodes.length, ∫ x in U n, φ x ∂η :=
      Finset.sum_congr rfl fun n _ => he n
    _ = ∫ x in ⋃ n, U n, φ x ∂η := hsum
    _ ≤ ∫ x, φ x ∂η := setIntegral_le_integral hφ hφ0

/-- Sum the actual fixed-time cell residual estimates over the true
disjoint planar leaf interiors. -/
theorem exists_shape_uniform_projected_cellResidualSum (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ Cc : ℝ, 0 < Cc ∧
      ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ),
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let C (n : Fin M.val.leafNodes.length) :=
          (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
        let R (n : Fin M.val.leafNodes.length) :=
          M.facetCellResidualInternal p n b (f s) d.val.value.val
        let O (n : Fin M.val.leafNodes.length) :=
          M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))
        let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
          planeNVBFacetDualResidualInternal Ω (f s) d.val.value.val b.val
        let G : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
          (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm L
        let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω G
        (∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖R n‖ ^ 2) ≤
          Cc * ((∫ x, ‖DG x‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)) +
            ∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖O n‖ ^ 2) := by
  obtain ⟨Cc,hCc,hcell⟩ := exists_shape_uniform_cellResidual_areaEfficiency p σ hσ
  refine ⟨Cc,hCc,?_⟩
  intro Ω r a hb hshape
  specialize hcell a hshape
  intro M W T f s B b d C R O L G DG
  let φ : NVBPlane → ℝ := fun x => ‖DG x‖ ^ 2
  have hφ : Integrable φ (volume.restrict (Ω : Set NVBPlane)) :=
    (Lp.memLp DG).integrable_norm_pow (by decide)
  have hGeom := M.cellIntegral_sum_le_domain_internal φ hφ (.of_forall fun _ => sq_nonneg _)
  change (∑ n : Fin M.val.leafNodes.length,
    ∫ x in C n, φ x ∂volume.restrict (Ω : Set NVBPlane)) ≤
    ∫ x, φ x ∂volume.restrict (Ω : Set NVBPlane) at hGeom
  have hPoint (n : Fin M.val.leafNodes.length) :
      volume.real (C n) * ‖R n‖ ^ 2 ≤ Cc *
        ((∫ x in C n, φ x ∂volume.restrict (Ω : Set NVBPlane)) +
          volume.real (C n) * ‖O n‖ ^ 2) := by
    have h := hcell M (M.val.leafNodes.get n) (List.get_mem _ n) W f s
    change volume.real (C n) * ‖R n‖ ^ 2 ≤ Cc *
      ((∫ x in C n, φ x ∂volume.restrict (Ω : Set NVBPlane)) +
        volume.real (C n) * ‖O n‖ ^ 2) at h
    exact h
  calc
    (∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖R n‖ ^ 2)
        ≤ ∑ n : Fin M.val.leafNodes.length,
            Cc * ((∫ x in C n, φ x ∂volume.restrict (Ω : Set NVBPlane)) +
              volume.real (C n) * ‖O n‖ ^ 2) := Finset.sum_le_sum fun n _ => hPoint n
    _ = Cc * ((∑ n : Fin M.val.leafNodes.length,
        ∫ x in C n, φ x ∂volume.restrict (Ω : Set NVBPlane)) +
          ∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖O n‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ Cc * ((∫ x, φ x ∂volume.restrict (Ω : Set NVBPlane)) +
          ∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖O n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hGeom _) hCc.le

theorem planeNVBProjected_cellResidualSum_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) :
    ∃ Cc : ℝ, 0 < Cc ∧
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ),
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let C (n : Fin M.val.leafNodes.length) :=
          (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
        let R (n : Fin M.val.leafNodes.length) :=
          M.facetCellResidualInternal p n b (f s) d.val.value.val
        let O (n : Fin M.val.leafNodes.length) :=
          M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))
        let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
          planeNVBFacetDualResidualInternal Ω (f s) d.val.value.val b.val
        let G : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
          (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm L
        let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω G
        (∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖R n‖ ^ 2) ≤
          Cc * ((∫ x, ‖DG x‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)) +
            ∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖O n‖ ^ 2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_projected_cellResidualSum p σ hσ
  exact ⟨C,hC,h a shape⟩

private theorem combine_cell_face_bounds
    (Cc K g o c f : ℝ) (hCc : 0 ≤ Cc) (hK : 0 ≤ K) (ho : 0 ≤ o)
    (hc : c ≤ Cc * (g + o)) (hf : f ≤ K * (g + c)) :
    c + f ≤ (Cc + K * (Cc + 1)) * (g + o) := by
  have hg : g ≤ g + o := le_add_of_nonneg_right ho
  have hf' : f ≤ K * (g + Cc * (g + o)) :=
    hf.trans (mul_le_mul_of_nonneg_left (add_le_add_right hc _) hK)
  calc
    c + f ≤ Cc * (g + o) + K * (g + Cc * (g + o)) := add_le_add hc hf'
    _ ≤ Cc * (g + o) + K * ((Cc + 1) * (g + o)) := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hK
      calc
        g + Cc * (g + o) ≤ (g + o) + Cc * (g + o) := add_le_add_left hg _
        _ = (Cc + 1) * (g + o) := by ring
    _ = (Cc + K * (Cc + 1)) * (g + o) := by ring

/-- The physical projected-trial residual at one time: both cell volumes
and exactly the directed interior-face jumps are bounded by one computed
dual residual and the actual cell load oscillations. -/
theorem exists_shape_uniform_projected_residualEfficiency (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ Ceff : ℝ, 0 < Ceff ∧
      ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ),
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let C (n : Fin M.val.leafNodes.length) :=
          (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
        let R (n : Fin M.val.leafNodes.length) :=
          M.facetCellResidualInternal p n b (f s) d.val.value.val
        let O (n : Fin M.val.leafNodes.length) :=
          M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))
        let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
          planeNVBFacetDualResidualInternal Ω (f s) d.val.value.val b.val
        let G : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
          (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm L
        let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω G
        ((∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖R n‖ ^ 2) +
          ∑ e : M.directedFacetIndexInternal,
            Real.sqrt (volume.real (C e.1)) *
              ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 b‖ ^ 2) ≤
          Ceff * ((∫ x, ‖DG x‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)) +
            ∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖O n‖ ^ 2) := by
  obtain ⟨Cc,hCc,hcell⟩ := exists_shape_uniform_projected_cellResidualSum p σ hσ
  obtain ⟨K,hK,hface⟩ := exists_shape_uniform_facetFluxJump_sumResidualEfficiency p σ hσ
  let Cstar := Cc + K * (Cc + 1)
  have hCstar : 0 < Cstar := by dsimp [Cstar]; positivity
  refine ⟨Cstar,hCstar,?_⟩
  intro Ω r a hb hshape
  specialize hcell a hshape
  specialize hface a hshape
  intro M W T f s B b d C R O L G DG
  let g := ∫ x, ‖DG x‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)
  let o := ∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖O n‖ ^ 2
  let c := ∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖R n‖ ^ 2
  let q := ∑ e : M.directedFacetIndexInternal,
    Real.sqrt (volume.real (C e.1)) *
      ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 b‖ ^ 2
  have ho : 0 ≤ o := Finset.sum_nonneg fun n _ =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hc := hcell M W f s
  change c ≤ Cc * (g + o) at hc
  have hf := hface M b (f s) d.val.value.val
  change q ≤ K * (g + c) at hf
  exact combine_cell_face_bounds Cc K g o c q hCc.le hK.le ho hc hf

theorem planeNVBProjected_residualEfficiency_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) :
    ∃ Ceff : ℝ, 0 < Ceff ∧
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ),
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let C (n : Fin M.val.leafNodes.length) :=
          (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
        let R (n : Fin M.val.leafNodes.length) :=
          M.facetCellResidualInternal p n b (f s) d.val.value.val
        let O (n : Fin M.val.leafNodes.length) :=
          M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))
        let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
          planeNVBFacetDualResidualInternal Ω (f s) d.val.value.val b.val
        let G : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
          (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm L
        let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω G
        ((∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖R n‖ ^ 2) +
          ∑ e : M.directedFacetIndexInternal,
            Real.sqrt (volume.real (C e.1)) *
              ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 b‖ ^ 2) ≤
          Ceff * ((∫ x, ‖DG x‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)) +
            ∑ n : Fin M.val.leafNodes.length, volume.real (C n) * ‖O n‖ ^ 2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_projected_residualEfficiency p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
