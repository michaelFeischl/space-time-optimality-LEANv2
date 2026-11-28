module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellLaplacianWeakIBPInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleResidualTestInternal

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Pair the actual selected finite-element cell Laplacian with a genuine
local Dirichlet test, using its physical polynomial representative. -/
theorem planeNVBCell_actualLaplacian_pair_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (n : PlaneNVBNode r)
    (hn : n ∈ M.val.leafNodes)
    (u : planeNVBConformingFESubmoduleInternal p M)
    (w : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩
      ⟨interior (a.nodeTriangle n).triangle.closedInterior, isOpen_interior⟩) :
    let t := a.nodeTriangle n
    let U := interior t.triangle.closedInterior
    let q := (M.cellPolynomialLinear_internal p n hn u).val
    let Δ := M.cellCoordinateLaplacianLp_internal p n hn u
    let V : Lp ℝ 2 (volume.restrict U) := w.value.val
    let GG : Lp NVBPlane 2 (volume.restrict U) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ w
    (∫ x in U, (Δ x) * V x) =
      -(∫ x in U, ∑ i : Fin 2,
        (GG x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)) := by
  intro t U q Δ V GG
  let K := t.triangle.closedInterior
  have hμ : volume.restrict U ≤ volume.restrict K :=
    Measure.restrict_mono_set volume interior_subset
  have hΔ : ∀ᵐ x ∂volume.restrict U,
      Δ x = MvPolynomial.eval (fun j => x j) (heatCellCoordinateLaplacianInternal 2 q) :=
    (M.cellCoordinateLaplacianLp_ae_internal p n hn u).filter_mono (ae_mono hμ)
  have hpair := planeNVBCell_polynomial_laplacian_weakIBP_internal t q w
  change (∫ x in U, ∑ i : Fin 2,
      (GG x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)) =
    -(∫ x in U, V x *
      MvPolynomial.eval (fun j => x j) (heatCellCoordinateLaplacianInternal 2 q)) at hpair
  have he : (∫ x in U, (Δ x) * V x) =
      (∫ x in U, V x *
        MvPolynomial.eval (fun j => x j) (heatCellCoordinateLaplacianInternal 2 q)) := by
    apply integral_congr_ae
    filter_upwards [hΔ] with x hx
    rw [hx]
    ring
  rw [he]
  linarith only [hpair]

/-- The physical cell residual `F - d_T + Δb` tested by a genuine local
Dirichlet value splits into the load/time part and the weak stiffness
pairing of the actual finite-element cell polynomial. -/
theorem planeNVBCell_actualResidual_pair_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (n : PlaneNVBNode r)
    (hn : n ∈ M.val.leafNodes)
    (u d : planeNVBConformingFESubmoduleInternal p M)
    (f : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (w : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩
      ⟨interior (a.nodeTriangle n).triangle.closedInterior, isOpen_interior⟩) :
    let t := a.nodeTriangle n
    let U := interior t.triangle.closedInterior
    let q := (M.cellPolynomialLinear_internal p n hn u).val
    let F := M.cellL2RestrictionInternal n hn f
    let dT := M.cellL2RestrictionInternal n hn d.val.value.val
    let Δ := M.cellCoordinateLaplacianLp_internal p n hn u
    let R := F - dT + Δ
    let V : Lp ℝ 2 (volume.restrict U) := w.value.val
    let GG : Lp NVBPlane 2 (volume.restrict U) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ w
    (∫ x in U, (R x) * V x) =
      (∫ x in U, (F x - dT x) * V x) -
      (∫ x in U, ∑ i : Fin 2,
        (GG x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)) := by
  intro t U q F dT Δ R V GG
  let μ := volume.restrict U
  have hμ : μ ≤ volume.restrict t.triangle.closedInterior :=
    Measure.restrict_mono_set volume interior_subset
  have hF : MemLp (F : NVBPlane → ℝ) 2 μ := (Lp.memLp F).mono_measure hμ
  have hdT : MemLp (dT : NVBPlane → ℝ) 2 μ := (Lp.memLp dT).mono_measure hμ
  have hΔ : MemLp (Δ : NVBPlane → ℝ) 2 μ := (Lp.memLp Δ).mono_measure hμ
  have hfirst : Integrable (fun x : NVBPlane => (F x - dT x) * V x) μ :=
    (hF.sub hdT).integrable_mul (Lp.memLp V)
  have hsecond : Integrable (fun x : NVBPlane => Δ x * V x) μ :=
    hΔ.integrable_mul (Lp.memLp V)
  have hR : (R : NVBPlane → ℝ) =ᵐ[μ]
      fun x => (F x - dT x) + Δ x := by
    filter_upwards [(Lp.coeFn_add (F-dT) Δ).filter_mono (ae_mono hμ),
      (Lp.coeFn_sub F dT).filter_mono (ae_mono hμ)] with x ha hs
    simp only [R, ha, hs, Pi.add_apply, Pi.sub_apply]
  have hsplit : (∫ x in U, (R x) * V x) =
      (∫ x in U, (F x - dT x) * V x) +
        (∫ x in U, Δ x * V x) := by
    calc
      _ = ∫ x in U, ((F x - dT x) + Δ x) * V x := by
        apply integral_congr_ae
        filter_upwards [hR] with x hx
        rw [hx]
      _ = _ := by
        simp_rw [add_mul]
        exact integral_add hfirst hsecond
  have hΔpair := planeNVBCell_actualLaplacian_pair_internal M p n hn u w
  change (∫ x in U, Δ x * V x) =
      -(∫ x in U, ∑ i : Fin 2,
        (GG x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)) at hΔpair
  rw [hsplit, hΔpair]
  ring

end SpaceTimeOptimality.Optimality

