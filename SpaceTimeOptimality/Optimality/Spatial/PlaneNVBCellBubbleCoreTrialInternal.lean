module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleResidualTestInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpectralModesInternal

/-! The projected residual in the element-bubble estimate on the actual
time-dependent spatial core projection of a comparison polynomial. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω

theorem exists_uniform_cellBubble_coreTrialResidual (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : PlaneNVBNode r)
      (hn : n∈M.val.leafNodes) (W : PolynomialModule ℝ (SpatialH10 n₂ Ω)) {T : {t : ℝ // 0<t}}
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (s : ℝ),
      let K := a.nodeTriangle n
      let P := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
      let u := PolynomialModule.eval s P
      let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal P)
      let F := M.cellL2RestrictionInternal n hn (f s)
      let dT := M.cellL2RestrictionInternal n hn d.val.value.val
      let Δ := M.cellCoordinateLaplacianLp_internal p n hn u
      let R := F-dT+Δ
      let ρ := K.searchValueProjectorInternal p.val F-dT+Δ
      HasDerivAt (fun t => (M.massProjectorInternal p (PolynomialModule.eval t W)).val) d.val s ∧
      ∃ ψ : Lp ℝ 2 (volume.restrict K.triangle.closedInterior),
        (∀ᵐ x ∂volume.restrict K.triangle.closedInterior,ψ x=K.cellBubbleInternal x*ρ x) ∧
        ‖ψ‖≤‖ρ‖ ∧ ‖ρ‖^2≤C*⟪ρ,ψ⟫_ℝ ∧
        ‖ρ‖^2≤C*(|⟪R,ψ⟫_ℝ|+‖F-K.searchValueProjectorInternal p.val F‖*‖ρ‖) ∧
        ‖R‖≤‖ρ‖+‖F-K.searchValueProjectorInternal p.val F‖ := by
  obtain ⟨C,hC,h⟩ := exists_uniform_cellBubble_residualTest p
  refine ⟨C,hC,?_⟩
  intro Ω r a hb
  specialize h a
  intro M n hn W T f s K P u d F dT Δ R ρ
  refine ⟨?_,h M n hn u d (f s)⟩
  let S := planeNVBConformingFESubmoduleInternal p M
  have he (t) : (M.massProjectorInternal p (PolynomialModule.eval t W)).val=S.subtypeL (PolynomialModule.eval t P) :=
    congrArg Subtype.val (PolynomialModule.eval_map ℝ (M.massProjectorInternal p).toLinearMap W t).symm
  rw [funext he]
  exact S.subtypeL.hasFDerivAt.comp_hasDerivAt s (heatPolynomialModule_hasDerivAt_eval_internal P s)

theorem planeNVBCellBubble_coreTrialResidual_internal (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ,0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : PlaneNVBNode r)
      (hn : n∈M.val.leafNodes) (W : PolynomialModule ℝ V₂) {T : {t : ℝ // 0<t}}
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (s : ℝ),
      let K := a.nodeTriangle n
      let P := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
      let u := PolynomialModule.eval s P
      let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal P)
      let F := M.cellL2RestrictionInternal n hn (f s)
      let dT := M.cellL2RestrictionInternal n hn d.val.value.val
      let Δ := M.cellCoordinateLaplacianLp_internal p n hn u
      let R := F-dT+Δ
      let ρ := K.searchValueProjectorInternal p.val F-dT+Δ
      HasDerivAt (fun t => (M.massProjectorInternal p (PolynomialModule.eval t W)).val) d.val s ∧
      ∃ ψ : Lp ℝ 2 (volume.restrict K.triangle.closedInterior),
        (∀ᵐ x ∂volume.restrict K.triangle.closedInterior,ψ x=K.cellBubbleInternal x*ρ x) ∧
        ‖ψ‖≤‖ρ‖ ∧ ‖ρ‖^2≤C*⟪ρ,ψ⟫_ℝ ∧
        ‖ρ‖^2≤C*(|⟪R,ψ⟫_ℝ|+‖F-K.searchValueProjectorInternal p.val F‖*‖ρ‖) ∧
        ‖R‖≤‖ρ‖+‖F-K.searchValueProjectorInternal p.val F‖ := by
  obtain ⟨C,hC,h⟩ := exists_uniform_cellBubble_coreTrialResidual p
  exact ⟨C,hC,h a⟩

end SpaceTimeOptimality.Optimality
