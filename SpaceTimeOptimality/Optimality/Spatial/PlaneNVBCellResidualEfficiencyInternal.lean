module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellResidualGlobalPairingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleCoreTrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalDualRieszBoundInternal

/-! Fixed-time physical planar cell residual efficiency for the actual
projected FE trial and computed dual defect, with a uniform constant. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- The closed-cell L² bubble class and the genuine open-cell H10 value
have the same pairing with every actual cell L² class. -/
theorem planeNVBCellBubble_closedInner_eq_openPair_internal
    (t : TwoDimNVBTriangle)
    (g ρ ψ : Lp ℝ 2 (volume.restrict t.triangle.closedInterior))
    (v : Lp ℝ 2 (volume.restrict (interior t.triangle.closedInterior)))
    (hψ : (ψ : NVBPlane → ℝ) =ᵐ[volume.restrict t.triangle.closedInterior]
      (fun x => t.cellBubbleInternal x * ρ x))
    (hv : (v : NVBPlane → ℝ) =ᵐ[volume.restrict (interior t.triangle.closedInterior)]
      (fun x => t.cellBubbleInternal x * ρ x)) :
    inner ℝ g ψ = ∫ x in interior t.triangle.closedInterior, g x * v x := by
  let K := t.triangle.closedInterior
  let U := interior K
  have hconv : Convex ℝ K := by
    dsimp [K]
    rw [← t.triangle.convexHull_eq_closedInterior]
    exact convex_convexHull _ _
  have hae : U =ᵐ[volume] K :=
    interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume)
  rw [L2.inner_def]
  change (∫ x, inner ℝ (g x) (ψ x) ∂volume.restrict K) = _
  rw [setIntegral_congr_set hae.symm]
  apply integral_congr_ae
  filter_upwards [hψ.filter_mono (ae_mono (Measure.restrict_mono_set volume interior_subset)), hv]
    with x h1 h2
  rw [Real.inner_apply, h1, h2]

/-- A nominal H10 value has no additional independent field after its L²
value: equality of scalar L² classes fixes the whole nominal carrier. -/
theorem planeNVBCellBubble_h10_eq_of_value_ae_internal
    (Ω : Opens NVBPlane)
    (u v : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (h : ((show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) :
        NVBPlane → ℝ) =ᵐ[volume.restrict (Ω : Set NVBPlane)]
      ((show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from v.value.val) :
        NVBPlane → ℝ)) : u = v := by
  have hv : u.value.val = v.value.val := Lp.ext h
  cases u with
  | mk u =>
    cases v with
    | mk v =>
      congr 1
      exact Subtype.ext hv

/-- The bubble producer's mesh-independent constant bounds any genuine
global H10 test with its actual zero-extended bubble value, including the
specific test returned by the residual pairing theorem. -/
theorem exists_shape_uniform_cellBubble_globalEnergy (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (z : PlaneNVBNode r) (hz : z ∈ M.val.leafNodes)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ)
        (wg : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω),
        let t := a.nodeTriangle z
        let U := interior t.triangle.closedInterior
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let F := M.cellL2RestrictionInternal z hz (f s)
        let ρ := t.searchValueProjectorInternal p.val F -
          M.cellL2RestrictionInternal z hz d.val.value.val +
          M.cellCoordinateLaplacianLp_internal p z hz b
        ((show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from wg.value.val) :
          NVBPlane → ℝ) =ᵐ[volume.restrict (Ω : Set NVBPlane)]
          U.indicator (fun x => t.cellBubbleInternal x * ρ x) →
        volume.real t.triangle.closedInterior *
          ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ ^ 2
            ≤ C * ‖ρ‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_cellBubble_coreTrialH10Energy p σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a hb hshape
  specialize h a hshape
  intro M z hz W T f s wg t U B b d F ρ hrep
  obtain ⟨P,hP,hρ,htest⟩ := h M z hz W f s
  obtain ⟨wc,vc,Gc,hvalue,hgradient,hvc,hGc,henergy⟩ := htest Ω (Or.inr rfl)
  have hcrep : ((show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from wc.value.val) :
      NVBPlane → ℝ) =ᵐ[volume.restrict (Ω : Set NVBPlane)]
      U.indicator (fun x => t.cellBubbleInternal x * ρ x) := by
    rw [hvalue]
    exact hvc
  have heq : wg = wc := planeNVBCellBubble_h10_eq_of_value_ae_internal Ω wg wc
    (hrep.trans hcrep.symm)
  subst wg
  change volume.real t.triangle.closedInterior * ‖Gc‖ ^ 2 ≤ C * ‖ρ‖ ^ 2 at henergy
  rw [hgradient]
  exact henergy

theorem planeNVBCellBubble_uniformGlobalEnergy_of_rep_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (z : PlaneNVBNode r) (hz : z ∈ M.val.leafNodes)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ)
        (wg : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω),
        let t := a.nodeTriangle z
        let U := interior t.triangle.closedInterior
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let F := M.cellL2RestrictionInternal z hz (f s)
        let ρ := t.searchValueProjectorInternal p.val F -
          M.cellL2RestrictionInternal z hz d.val.value.val +
          M.cellCoordinateLaplacianLp_internal p z hz b
        ((show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from wg.value.val) :
          NVBPlane → ℝ) =ᵐ[volume.restrict (Ω : Set NVBPlane)]
          U.indicator (fun x => t.cellBubbleInternal x * ρ x) →
        volume.real t.triangle.closedInterior *
          ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ ^ 2
            ≤ C * ‖ρ‖ ^ 2 := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_cellBubble_globalEnergy p σ hσ
  exact ⟨C,hC,h a shape⟩

/-- Uniform producer bounds for the *same* global bubble that pairs with
the actual fixed-time dual defect. -/
theorem exists_shape_uniform_cellBubble_residualWitness (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ Cm Cg : ℝ, 0 < Cm ∧ 0 < Cg ∧
      ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (z : PlaneNVBNode r) (hz : z ∈ M.val.leafNodes)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ),
        let t := a.nodeTriangle z
        let U := interior t.triangle.closedInterior
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let F := M.cellL2RestrictionInternal z hz (f s)
        let dT := M.cellL2RestrictionInternal z hz d.val.value.val
        let Δ := M.cellCoordinateLaplacianLp_internal p z hz b
        let R := F - dT + Δ
        let ρ := t.searchValueProjectorInternal p.val F - dT + Δ
        let osc := F - t.searchValueProjectorInternal p.val F
        let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let A := heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J (f s)) -
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J d.val.value.val) -
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from A b.val)
        ∃ wg : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω,
          ‖ρ‖ ^ 2 ≤ Cm * (|L wg| + ‖osc‖ * ‖ρ‖) ∧
          ‖R‖ ≤ ‖ρ‖ + ‖osc‖ ∧
          volume.real t.triangle.closedInterior *
            ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ ^ 2
              ≤ Cg * ‖ρ‖ ^ 2 ∧
          (∀ᵐ x ∂volume.restrict (Ω : Set NVBPlane),
            x ∉ t.triangle.closedInterior →
              ((show Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) from
                SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg) :
                NVBPlane → NVBPlane) x = 0) := by
  obtain ⟨Cm,hCm,hmass⟩ := exists_uniform_cellBubble_coreTrialResidual p
  obtain ⟨Cg,hCg,henergy⟩ := exists_shape_uniform_cellBubble_globalEnergy p σ hσ
  refine ⟨Cm,Cg,hCm,hCg,?_⟩
  intro Ω r a hb hshape
  specialize hmass a
  specialize henergy a hshape
  intro M z hz W T f s t U B b d F dT Δ R ρ osc J A L
  obtain ⟨hderiv,ψ,hψ,hψnorm,hρmass,hρres,hR⟩ := hmass M z hz W f s
  obtain ⟨wl,wg,hpair,P,hP,hρpoly,hwl,hwg,hDL,hDG,Cl,hCl,hEl,hEg⟩ :=
    planeNVBCellBubble_globalResidual_pair_internal M p z hz W f s
  refine ⟨wg,?_,hR,?_,?_⟩
  · have hclose := planeNVBCellBubble_closedInner_eq_openPair_internal t R ρ ψ wl.value.val hψ hwl
    rw [hclose, ← hpair] at hρres
    exact hρres
  · exact henergy M z hz W f s wg hwg
  · filter_upwards [hDG] with x hx
    intro hnot
    rw [hx, Set.indicator_of_notMem (fun hu => hnot (interior_subset hu))]

theorem planeNVBCellBubble_uniformResidualWitness_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) :
    ∃ Cm Cg : ℝ, 0 < Cm ∧ 0 < Cg ∧
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (z : PlaneNVBNode r) (hz : z ∈ M.val.leafNodes)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ),
        let t := a.nodeTriangle z
        let U := interior t.triangle.closedInterior
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let F := M.cellL2RestrictionInternal z hz (f s)
        let dT := M.cellL2RestrictionInternal z hz d.val.value.val
        let Δ := M.cellCoordinateLaplacianLp_internal p z hz b
        let R := F - dT + Δ
        let ρ := t.searchValueProjectorInternal p.val F - dT + Δ
        let osc := F - t.searchValueProjectorInternal p.val F
        let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let A := heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J (f s)) -
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J d.val.value.val) -
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from A b.val)
        ∃ wg : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω,
          ‖ρ‖ ^ 2 ≤ Cm * (|L wg| + ‖osc‖ * ‖ρ‖) ∧
          ‖R‖ ≤ ‖ρ‖ + ‖osc‖ ∧
          volume.real t.triangle.closedInterior *
            ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ ^ 2
              ≤ Cg * ‖ρ‖ ^ 2 ∧
          (∀ᵐ x ∂volume.restrict (Ω : Set NVBPlane),
            x ∉ t.triangle.closedInterior →
              ((show Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) from
                SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg) :
                NVBPlane → NVBPlane) x = 0) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨Cm,Cg,hCm,hCg,h⟩ := exists_shape_uniform_cellBubble_residualWitness p σ hσ
  exact ⟨Cm,Cg,hCm,hCg,h a shape⟩

/-- The scalar absorption step for cell efficiency, with area as the
physical squared length scale. -/
theorem planeNVBCellEfficiency_scalar_internal
    (Cm Cg A x y z d v : ℝ)
    (hCm : 0 < Cm) (hCg : 0 < Cg) (hA : 0 < A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hmass : x ^ 2 ≤ Cm * (y * d + z * x))
    (hgrad : A * d ^ 2 ≤ Cg * x ^ 2)
    (hres : v ≤ x + z) :
    A * v ^ 2 ≤
      (2 * Cm ^ 2 * Cg + 2 * (Cm + 1) ^ 2) * (y ^ 2 + A * z ^ 2) := by
  let h := Real.sqrt A
  let g := Real.sqrt Cg
  have hhn : 0 ≤ h := Real.sqrt_nonneg _
  have hgn : 0 ≤ g := Real.sqrt_nonneg _
  have hh : h ^ 2 = A := Real.sq_sqrt hA.le
  have hg : g ^ 2 = Cg := Real.sq_sqrt hCg.le
  have hgd : h * d ≤ g * x := by
    have hsq : (h * d) ^ 2 ≤ (g * x) ^ 2 := by
      nlinarith only [hgrad, hh, hg]
    nlinarith only [hsq, mul_nonneg hhn hd, mul_nonneg hgn hx]
  have hyd : h * y * d ≤ g * y * x := by
    calc
      h * y * d = y * (h * d) := by ring
      _ ≤ y * (g * x) := mul_le_mul_of_nonneg_left hgd hy
      _ = _ := by ring
  have hscaled : (h * x) * x ≤ (Cm * g * y + Cm * h * z) * x := by
    calc
      (h * x) * x = h * x ^ 2 := by ring
      _ ≤ Cm * (h * y * d + h * z * x) := by
        calc
          h * x ^ 2 ≤ h * (Cm * (y * d + z * x)) :=
            mul_le_mul_of_nonneg_left hmass hhn
          _ = _ := by ring
      _ ≤ Cm * (g * y * x + h * z * x) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hyd _) hCm.le
      _ = (Cm * g * y + Cm * h * z) * x := by ring
  have hlinear : h * v ≤ Cm * g * y + (Cm + 1) * h * z := by
    by_cases hx0 : x = 0
    · subst x
      have : v ≤ z := by simpa using hres
      have hvr : h * v ≤ h * z := mul_le_mul_of_nonneg_left this hhn
      have hextra : 0 ≤ Cm * g * y + Cm * h * z := by positivity
      nlinarith only [hvr, hextra]
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hstep : h * x ≤ Cm * g * y + Cm * h * z :=
        le_of_mul_le_mul_right hscaled hxp
      have hvr : h * v ≤ h * x + h * z := by
        calc
          h * v ≤ h * (x + z) := mul_le_mul_of_nonneg_left hres hhn
          _ = _ := by ring
      linarith
  have hright : 0 ≤ Cm * g * y + (Cm + 1) * h * z := by positivity
  have hsq : (h * v) ^ 2 ≤
      2 * (Cm * g * y) ^ 2 + 2 * ((Cm + 1) * h * z) ^ 2 := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hhn hv) hlinear 2
    nlinarith only [hpow, sq_nonneg (Cm * g * y - (Cm + 1) * h * z)]
  have hcoef₁ : 0 ≤ 2 * Cm ^ 2 * Cg := by positivity
  have hcoef₂ : 0 ≤ 2 * (Cm + 1) ^ 2 := by positivity
  have hzsq : 0 ≤ A * z ^ 2 := mul_nonneg hA.le (sq_nonneg _)
  have hsq' : A * v ^ 2 ≤
      (2 * Cm ^ 2 * Cg) * y ^ 2 + (2 * (Cm + 1) ^ 2) * (A * z ^ 2) := by
    calc
      A * v ^ 2 = (h * v) ^ 2 := by rw [←hh]; ring
      _ ≤ 2 * (Cm * g * y) ^ 2 + 2 * ((Cm + 1) * h * z) ^ 2 := hsq
      _ = _ := by rw [←hh, ←hg]; ring
  calc
    A * v ^ 2 ≤ (2 * Cm ^ 2 * Cg) * y ^ 2 +
        (2 * (Cm + 1) ^ 2) * (A * z ^ 2) := hsq'
    _ ≤ (2 * Cm ^ 2 * Cg + 2 * (Cm + 1) ^ 2) * (y ^ 2 + A * z ^ 2) := by
      nlinarith only [mul_nonneg hcoef₁ hzsq,
        mul_nonneg hcoef₂ (sq_nonneg y)]

/-- Fixed-time element residual efficiency against the explicitly computed
dual defect. Its constant depends only on the degree and common shape bound. -/
theorem exists_shape_uniform_cellResidual_areaEfficiency (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (z : PlaneNVBNode r) (hz : z ∈ M.val.leafNodes)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ),
        let t := a.nodeTriangle z
        let K := t.triangle.closedInterior
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let F := M.cellL2RestrictionInternal z hz (f s)
        let dT := M.cellL2RestrictionInternal z hz d.val.value.val
        let Δ := M.cellCoordinateLaplacianLp_internal p z hz b
        let R := F - dT + Δ
        let osc := F - t.searchValueProjectorInternal p.val F
        let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let A := heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J (f s)) -
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J d.val.value.val) -
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from A b.val)
        let G : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
          (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm L
        let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω G
        volume.real K * ‖R‖ ^ 2 ≤
          C * ((∫ x in K, ‖DG x‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)) +
            volume.real K * ‖osc‖ ^ 2) := by
  obtain ⟨Cm,Cg,hCm,hCg,hpacket⟩ :=
    exists_shape_uniform_cellBubble_residualWitness p σ hσ
  let C := 2 * Cm ^ 2 * Cg + 2 * (Cm + 1) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Ω r a hb hshape
  specialize hpacket a hshape
  intro M z hz W T f s t K B b d F dT Δ R osc J A L G DG
  obtain ⟨wg,hρres,hR,hGrad,hSupport⟩ := hpacket M z hz W f s
  let ρ := t.searchValueProjectorInternal p.val F - dT + Δ
  have hK : MeasurableSet K := t.triangle.isClosed_closedInterior.measurableSet
  let hF : MemLp (K.indicator (DG : NVBPlane → NVBPlane)) 2
      (volume.restrict (Ω : Set NVBPlane)) :=
    (Lp.memLp DG).indicator hK.nullMeasurableSet
  let Fpatch := hF.toLp (K.indicator (DG : NVBPlane → NVBPlane))
  have hdual := planeNVBLocalDualRiesz_bound_internal Ω K hK
    (show SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω from L) wg hSupport
  change |L wg| ≤ ‖Fpatch‖ *
    ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ at hdual
  have hmass : ‖ρ‖ ^ 2 ≤ Cm *
      (‖Fpatch‖ * ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ +
        ‖osc‖ * ‖ρ‖) :=
    hρres.trans (mul_le_mul_of_nonneg_left (add_le_add_left hdual _) hCm.le)
  have harea : 0 < volume.real K := t.area_pos_internal
  have hscalar := planeNVBCellEfficiency_scalar_internal Cm Cg (volume.real K)
    ‖ρ‖ ‖Fpatch‖ ‖osc‖
    ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ ‖R‖
    hCm hCg harea (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hmass hGrad hR
  have hpatch := planeNVBLocalDualRiesz_patchNormSq_internal Ω K hK
    (show SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω from L)
  change ‖Fpatch‖ ^ 2 = ∫ x in K, ‖DG x‖ ^ 2
    ∂volume.restrict (Ω : Set NVBPlane) at hpatch
  change volume.real K * ‖R‖ ^ 2 ≤
    C * (‖Fpatch‖ ^ 2 + volume.real K * ‖osc‖ ^ 2) at hscalar
  rw [hpatch] at hscalar
  exact hscalar

theorem planeNVBCellResidual_areaEfficiency_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (z : PlaneNVBNode r) (hz : z ∈ M.val.leafNodes)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        {T : {t : ℝ // 0 < t}}
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val))) (s : ℝ),
        let t := a.nodeTriangle z
        let K := t.triangle.closedInterior
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let b := PolynomialModule.eval s B
        let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
        let F := M.cellL2RestrictionInternal z hz (f s)
        let dT := M.cellL2RestrictionInternal z hz d.val.value.val
        let Δ := M.cellCoordinateLaplacianLp_internal p z hz b
        let R := F - dT + Δ
        let osc := F - t.searchValueProjectorInternal p.val F
        let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let A := heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J (f s)) -
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J d.val.value.val) -
          (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from A b.val)
        let G : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
          (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm L
        let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω G
        volume.real K * ‖R‖ ^ 2 ≤
          C * ((∫ x in K, ‖DG x‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)) +
            volume.real K * ‖osc‖ ^ 2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_cellResidual_areaEfficiency p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality

