module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleMassInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForcingPolynomialInternal

/-! The actual core residual and its projected polynomial surrogate
tested against the physical element bubble, using the original load and
the selected local polynomial for the broken Laplacian. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem exists_bubble_test (t : TwoDimNVBTriangle)
    (g : Lp ℝ 2 (volume.restrict t.triangle.closedInterior)) :
    ∃ ψ : Lp ℝ 2 (volume.restrict t.triangle.closedInterior),
      (∀ᵐ x ∂volume.restrict t.triangle.closedInterior,ψ x=t.cellBubbleInternal x*g x) ∧
      ‖ψ‖≤‖g‖ ∧ ⟪g,ψ⟫_ℝ=∫ x in t.triangle.closedInterior,t.cellBubbleInternal x*(g x)^2 := by
  let ψ := fun x => t.cellBubbleInternal x*g x
  have hle : ∀ᵐ x ∂volume.restrict t.triangle.closedInterior,‖ψ x‖≤‖g x‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) t.triangle.isClosed_closedInterior.measurableSet] with x hx
    obtain ⟨hn,hb⟩ := t.cellBubble_bounds_internal x hx
    change ‖t.cellBubbleInternal x*g x‖≤_
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _)
  have hm : MemLp ψ 2 (volume.restrict t.triangle.closedInterior) :=
    (Lp.memLp g).of_le (t.cellBubble_continuous_internal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) hle
  let y := hm.toLp ψ
  have hy : ⇑y=ᵐ[volume.restrict t.triangle.closedInterior] ψ := hm.coeFn_toLp
  refine ⟨y,hy,?_,?_⟩
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hy,hle] with x hx h
    exact hx ▸ h
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hy] with x hx
    rw [hx,Real.inner_apply]
    change g x*(t.cellBubbleInternal x*g x)=_
    ring

theorem exists_uniform_cellBubble_residualTest (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : PlaneNVBNode r)
      (hn : n∈M.val.leafNodes) (u d : planeNVBConformingFESubmoduleInternal p M)
      (f : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
      let t := a.nodeTriangle n
      let F := M.cellL2RestrictionInternal n hn f
      let dt := M.cellL2RestrictionInternal n hn d.val.value.val
      let Δ := M.cellCoordinateLaplacianLp_internal p n hn u
      let R := F-dt+Δ
      let ρ := t.searchValueProjectorInternal p.val F-dt+Δ
      let osc := F-t.searchValueProjectorInternal p.val F
      ∃ ψ : Lp ℝ 2 (volume.restrict t.triangle.closedInterior),
        (∀ᵐ x ∂volume.restrict t.triangle.closedInterior,ψ x=t.cellBubbleInternal x*ρ x) ∧
        ‖ψ‖≤‖ρ‖ ∧ ‖ρ‖^2≤C*⟪ρ,ψ⟫_ℝ ∧
        ‖ρ‖^2≤C*(|⟪R,ψ⟫_ℝ|+‖osc‖*‖ρ‖) ∧ ‖R‖≤‖ρ‖+‖osc‖ := by
  obtain ⟨C,hC,h⟩ := planeNVBCellBubble_projectedMass_internal p.val
  refine ⟨C,hC,?_⟩
  intro Ω r a
  intro M n hn u d f t F dt Δ R ρ osc
  let S := (t.searchPolynomialMapInternal p.val).range
  have hd : dt∈S := ⟨M.cellPolynomialLinear_internal p n hn d,(M.searchCellValue_eq_polynomial_internal p n hn d).symm⟩
  let q := M.cellPolynomialLinear_internal p n hn u
  have hΔ : Δ∈S := by
    refine ⟨⟨heatCellCoordinateLaplacianInternal 2 q.val,planeNVBSearchCell_laplacian_mem_polynomials_internal q⟩,?_⟩
    apply Lp.ext
    exact (t.searchPolynomialMap_ae_internal p.val _).trans (M.cellCoordinateLaplacianLp_ae_internal p n hn u).symm
  have hρ : ρ∈S := S.add_mem (S.sub_mem (t.searchValueProjector_spec_internal p.val F).1 hd) hΔ
  obtain ⟨ψ,hψ,hnorm,hpair⟩ := exists_bubble_test t ρ
  have lower : ‖ρ‖^2≤C*⟪ρ,ψ⟫_ℝ := (h t ρ hρ).trans_eq (congrArg (C*·) hpair.symm)
  have split : R=ρ+osc := by dsimp only [R,ρ,osc]; abel
  have he : ⟪ρ,ψ⟫_ℝ=⟪R,ψ⟫_ℝ-⟪osc,ψ⟫_ℝ := by
    apply eq_sub_of_add_eq
    exact (inner_add_left ρ osc ψ).symm.trans (congrArg (fun z => ⟪z,ψ⟫_ℝ) split.symm)
  have hneg : -⟪osc,ψ⟫_ℝ≤‖osc‖*‖ρ‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
  refine ⟨ψ,hψ,hnorm,lower,lower.trans (mul_le_mul_of_nonneg_left ?_ hC.le),split ▸ norm_add_le _ _⟩
  rw [he,sub_eq_add_neg]
  exact add_le_add (le_abs_self _) hneg

theorem planeNVBCellBubble_residualTest_internal {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ,0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : PlaneNVBNode r)
      (hn : n∈M.val.leafNodes) (u d : planeNVBConformingFESubmoduleInternal p M)
      (f : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
      let t := a.nodeTriangle n
      let F := M.cellL2RestrictionInternal n hn f
      let dt := M.cellL2RestrictionInternal n hn d.val.value.val
      let Δ := M.cellCoordinateLaplacianLp_internal p n hn u
      let R := F-dt+Δ
      let ρ := t.searchValueProjectorInternal p.val F-dt+Δ
      let osc := F-t.searchValueProjectorInternal p.val F
      ∃ ψ : Lp ℝ 2 (volume.restrict t.triangle.closedInterior),
        (∀ᵐ x ∂volume.restrict t.triangle.closedInterior,ψ x=t.cellBubbleInternal x*ρ x) ∧
        ‖ψ‖≤‖ρ‖ ∧ ‖ρ‖^2≤C*⟪ρ,ψ⟫_ℝ ∧
        ‖ρ‖^2≤C*(|⟪R,ψ⟫_ℝ|+‖osc‖*‖ρ‖) ∧ ‖R‖≤‖ρ‖+‖osc‖ := by
  obtain ⟨C,hC,h⟩ := exists_uniform_cellBubble_residualTest p
  exact ⟨C,hC,h a⟩

end SpaceTimeOptimality.Optimality
