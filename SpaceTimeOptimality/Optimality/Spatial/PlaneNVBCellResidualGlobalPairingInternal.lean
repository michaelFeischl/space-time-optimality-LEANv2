module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellResidualDualPairingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionCoreInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellWeakGradientInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingFunctionalInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- A supported global representative pairs exactly like its local
representative on the physical interior; the measures are the actual
restricted Lebesgue measures. -/
theorem planeNVBCell_zeroExtension_scalar_pair_internal
    (Ω : Opens NVBPlane) (U : Set NVBPlane) (hU : MeasurableSet U)
    (hsub : U ⊆ (Ω : Set NVBPlane))
    (f φ : NVBPlane → ℝ)
    (vg : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)))
    (vl : Lp ℝ 2 (volume.restrict U))
    (hg : (vg : NVBPlane → ℝ) =ᵐ[volume.restrict (Ω : Set NVBPlane)] U.indicator φ)
    (hl : (vl : NVBPlane → ℝ) =ᵐ[volume.restrict U] φ) :
    (∫ x in (Ω : Set NVBPlane), f x * vg x) =
      ∫ x in U, f x * vl x := by
  have hglobal : (∫ x in (Ω : Set NVBPlane), f x * vg x) =
      ∫ x in (Ω : Set NVBPlane), U.indicator (fun x => f x * φ x) x := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
    by_cases h : x ∈ U <;> simp [h]
  rw [hglobal, integral_indicator hU]
  have hm : (volume.restrict (Ω : Set NVBPlane)).restrict U = volume.restrict U :=
    Measure.restrict_restrict_of_subset hsub
  rw [hm]
  apply integral_congr_ae
  filter_upwards [hl] with x hx
  rw [hx]

/-- The same zero-extension integral identity for physical vector gradients. -/
theorem planeNVBCell_zeroExtension_vector_pair_internal
    (Ω : Opens NVBPlane) (U : Set NVBPlane) (hU : MeasurableSet U)
    (hsub : U ⊆ (Ω : Set NVBPlane))
    (f φ : NVBPlane → NVBPlane)
    (vg : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)))
    (vl : Lp NVBPlane 2 (volume.restrict U))
    (hg : (vg : NVBPlane → NVBPlane) =ᵐ[volume.restrict (Ω : Set NVBPlane)] U.indicator φ)
    (hl : (vl : NVBPlane → NVBPlane) =ᵐ[volume.restrict U] φ) :
    (∫ x in (Ω : Set NVBPlane), inner ℝ (f x) (vg x)) =
      ∫ x in U, inner ℝ (f x) (vl x) := by
  have hglobal : (∫ x in (Ω : Set NVBPlane), inner ℝ (f x) (vg x)) =
      ∫ x in (Ω : Set NVBPlane), U.indicator (fun x => inner ℝ (f x) (φ x)) x := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
    by_cases h : x ∈ U <;> simp [h]
  rw [hglobal, integral_indicator hU]
  have hm : (volume.restrict (Ω : Set NVBPlane)).restrict U = volume.restrict U :=
    Measure.restrict_restrict_of_subset hsub
  rw [hm]
  apply integral_congr_ae
  filter_upwards [hl] with x hx
  rw [hx]

/-- The installed bubble construction supplies one local and one global
Dirichlet test with exactly matching scalar pairings for every actual
spatial load value. -/
theorem planeNVBCellBubble_globalLocalValuePair_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (z : PlaneNVBNode r)
    (hz : z ∈ M.val.leafNodes)
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    {T : {t : ℝ // 0 < t}}
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) (s : ℝ) :
    let t := a.nodeTriangle z
    let U := interior t.triangle.closedInterior
    let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
    let b := PolynomialModule.eval s B
    let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
    let F := M.cellL2RestrictionInternal z hz (f s)
    let ρ := t.searchValueProjectorInternal p.val F -
      M.cellL2RestrictionInternal z hz d.val.value.val +
      M.cellCoordinateLaplacianLp_internal p z hz b
    ∃ (wl : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩)
      (wg : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω),
      (∀ h : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω,
          let H : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := h
          (∫ x in (Ω : Set NVBPlane),
            H x *
              (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from wg.value.val) x) =
            ∫ x in U, H x *
              (show Lp ℝ 2 (volume.restrict U) from wl.value.val) x) ∧
      ((∀ H : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)),
          let GW : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
            SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg
          let DL : Lp NVBPlane 2 (volume.restrict U) :=
            SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ wl
          (∫ x in (Ω : Set NVBPlane),
            inner ℝ (H x) (GW x)) =
            ∫ x in U, inner ℝ (H x) (DL x))) ∧
      ∃ P : MvPolynomial (Fin 2) ℝ,
        P.totalDegree ≤ p.val ∧
        (ρ : NVBPlane → ℝ) =ᵐ[volume.restrict t.triangle.closedInterior]
          (fun x => MvPolynomial.eval (fun j => x j) P) ∧
        (show Lp ℝ 2 (volume.restrict U) from wl.value.val) =ᵐ[volume.restrict U]
          (fun x => t.cellBubbleInternal x * ρ x) ∧
        (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from wg.value.val) =ᵐ[
          volume.restrict (Ω : Set NVBPlane)]
          U.indicator (fun x => t.cellBubbleInternal x * ρ x) ∧
        (show Lp NVBPlane 2 (volume.restrict U) from
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ wl) =ᵐ[
          volume.restrict U]
          gradient (fun x => t.cellBubbleInternal x *
            MvPolynomial.eval (fun j => x j) P) ∧
        (show Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) from
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg) =ᵐ[
          volume.restrict (Ω : Set NVBPlane)]
          U.indicator (gradient (fun x => t.cellBubbleInternal x *
            MvPolynomial.eval (fun j => x j) P)) ∧
        ∃ C : ℝ, 0 < C ∧
          volume.real t.triangle.closedInterior *
            ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ wl‖ ^ 2
              ≤ C * ‖ρ‖ ^ 2 ∧
          volume.real t.triangle.closedInterior *
            ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ ^ 2
              ≤ C * ‖ρ‖ ^ 2 := by
  intro t U B b d F ρ
  obtain ⟨C, hC, h⟩ := planeNVBCellBubble_coreTrialH10Energy_internal (a:=a) p
  obtain ⟨P,hP,hρ,htest⟩ := h M z hz W f s
  let D : Opens NVBPlane := ⟨U, isOpen_interior⟩
  obtain ⟨wl, vl, Gl, hwl, hGl, hvl, hgradl, hEl⟩ := htest D (Or.inl rfl)
  obtain ⟨wg, vg, Gg, hwg, hGg, hvg, hgradg, hEg⟩ := htest Ω (Or.inr rfl)
  refine ⟨wl,wg,?_,?_,?_⟩
  · intro hload H
    let φ := fun x : NVBPlane => t.cellBubbleInternal x * ρ x
    have hl : (show Lp ℝ 2 (volume.restrict U) from wl.value.val) =ᵐ[
        volume.restrict U] φ := by
      rw [hwl]
      change ⇑vl =ᵐ[volume.restrict U] U.indicator φ at hvl
      filter_upwards [hvl, self_mem_ae_restrict isOpen_interior.measurableSet] with x hx hm
      simpa only [Set.indicator_of_mem hm] using hx
    have hg : (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from wg.value.val) =ᵐ[
        volume.restrict (Ω : Set NVBPlane)] U.indicator φ := by
      rw [hwg]
      exact hvg
    exact planeNVBCell_zeroExtension_scalar_pair_internal Ω U isOpen_interior.measurableSet
      (M.cell_interior_nonempty_subset_domain_internal z hz).2
      (H : NVBPlane → ℝ) φ _ _ hg hl
  · intro H GW DL
    let φ := gradient (fun x : NVBPlane => t.cellBubbleInternal x *
      MvPolynomial.eval (fun j => x j) P)
    have hl : (DL : NVBPlane → NVBPlane) =ᵐ[volume.restrict U] φ := by
      change DL = Gl at hGl
      rw [hGl]
      change ⇑Gl =ᵐ[volume.restrict U] U.indicator φ at hgradl
      filter_upwards [hgradl, self_mem_ae_restrict isOpen_interior.measurableSet] with x hx hm
      simpa only [Set.indicator_of_mem hm] using hx
    have hg : (GW : NVBPlane → NVBPlane) =ᵐ[
        volume.restrict (Ω : Set NVBPlane)] U.indicator φ := by
      change GW = Gg at hGg
      rw [hGg]
      exact hgradg
    exact planeNVBCell_zeroExtension_vector_pair_internal Ω U isOpen_interior.measurableSet
      (M.cell_interior_nonempty_subset_domain_internal z hz).2
      (H : NVBPlane → NVBPlane) φ _ _ hg hl
  · let φ := fun x : NVBPlane => t.cellBubbleInternal x * ρ x
    let Φ := gradient (fun x : NVBPlane => t.cellBubbleInternal x *
      MvPolynomial.eval (fun j => x j) P)
    have hvl' : (show Lp ℝ 2 (volume.restrict U) from wl.value.val) =ᵐ[
        volume.restrict U] φ := by
      rw [hwl]
      change ⇑vl =ᵐ[volume.restrict U] U.indicator φ at hvl
      filter_upwards [hvl, self_mem_ae_restrict isOpen_interior.measurableSet] with x hx hm
      simpa only [Set.indicator_of_mem hm] using hx
    have hGl' : (show Lp NVBPlane 2 (volume.restrict U) from
        SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ wl) =ᵐ[
        volume.restrict U] Φ := by
      rw [hGl]
      change ⇑Gl =ᵐ[volume.restrict U] U.indicator Φ at hgradl
      filter_upwards [hgradl, self_mem_ae_restrict isOpen_interior.measurableSet] with x hx hm
      simpa only [Set.indicator_of_mem hm] using hx
    refine ⟨P,hP,hρ,hvl',?_,hGl',?_,C,hC,?_,?_⟩
    · rw [hwg]
      exact hvg
    · rw [hGg]
      exact hgradg
    · change volume.real t.triangle.closedInterior * ‖Gl‖ ^ 2 ≤ C * ‖ρ‖ ^ 2 at hEl
      rw [hGl]
      exact hEl
    · change volume.real t.triangle.closedInterior * ‖Gg‖ ^ 2 ≤ C * ‖ρ‖ ^ 2 at hEg
      rw [hGg]
      exact hEg

/-- The actual pivot and variational Laplacian act by their physical
global value and weak-gradient integrals. -/
theorem planeNVBGlobalResidual_action_eq_integrals_internal
    (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (f d : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (u w : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
    let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
    let A := heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
    let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
      (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J f) -
      (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J d) -
      (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from A u)
    let F : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := f
    let D : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := d
    let V : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := w.value.val
    let GU : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω u
    let GW : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω w
    L w = (∫ x in (Ω : Set NVBPlane), F x * V x) -
      (∫ x in (Ω : Set NVBPlane), D x * V x) -
      (∫ x in (Ω : Set NVBPlane), inner ℝ (GU x) (GW x)) := by
  intro J A L F D V GU GW
  have hf := spatialGelfandPivotCLMInternal_apply_apply ⟨2, Nat.zero_lt_succ 1⟩ Ω f w
  have hd := spatialGelfandPivotCLMInternal_apply_apply ⟨2, Nat.zero_lt_succ 1⟩ Ω d w
  have hu := heatVariationalLaplacianInternal_apply ⟨2, Nat.zero_lt_succ 1⟩ Ω u w
  let Jf : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) := J f
  let Jd : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) := J d
  let Au : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) := A u
  have hf' : Jf w = inner ℝ f w.value.val := hf
  have hd' : Jd w = inner ℝ d w.value.val := hd
  have hu' : Au w = inner ℝ (u.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω)
      (w.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω) := hu
  change (Jf - Jd - Au) w = _
  rw [sub_apply, sub_apply, hf', hd', hu']
  change inner ℝ F V - inner ℝ D V - inner ℝ GU GW = _
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  simp only [Real.inner_apply]

/-- On the physical open cell, the actual global weak FE gradient is its
selected polynomial coordinate gradient almost everywhere. -/
theorem planeNVBCell_FE_gradient_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (z : PlaneNVBNode r)
    (hz : z ∈ M.val.leafNodes)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    let t := a.nodeTriangle z
    let U := interior t.triangle.closedInterior
    let q := M.cellPolynomialLinear_internal p z hz u
    let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω u.val
    (G : NVBPlane → NVBPlane) =ᵐ[volume.restrict U]
      TwoDimNVBTriangle.searchCellGradientValueInternal q.val := by
  intro t U q G
  have hμ : volume.restrict U ≤ volume.restrict t.triangle.closedInterior :=
    Measure.restrict_mono_set volume interior_subset
  have h := M.searchCellGradient_eq_polynomial_internal p z hz u
  have hr := planeNVBSearchCellRestrictLp_ae_internal
    (a.searchCellMeasure_le_domain_internal z) G
  rw [h] at hr
  have he : (t.searchGradientMapInternal p.val q : NVBPlane → NVBPlane) =ᵐ[
      volume.restrict t.triangle.closedInterior]
      TwoDimNVBTriangle.searchCellGradientValueInternal q.val :=
    (t.searchCellGradientValue_memLp_internal q.val).coeFn_toLp
  exact (hr.symm.trans he).filter_mono (ae_mono hμ)

/-- The actual fixed-time projected FE residual tested by the bubble's
global zero extension is exactly its physical interior cell residual
integral. No heat-equation solution or efficiency estimate is used. -/
theorem planeNVBCellBubble_globalResidual_pair_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (z : PlaneNVBNode r)
    (hz : z ∈ M.val.leafNodes)
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    {T : {t : ℝ // 0 < t}}
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) (s : ℝ) :
    let t := a.nodeTriangle z
    let U := interior t.triangle.closedInterior
    let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
    let b := PolynomialModule.eval s B
    let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
    let F := M.cellL2RestrictionInternal z hz (f s)
    let dT := M.cellL2RestrictionInternal z hz d.val.value.val
    let Δ := M.cellCoordinateLaplacianLp_internal p z hz b
    let ρ := t.searchValueProjectorInternal p.val F - dT + Δ
    let R := F - dT + Δ
    let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
    let A := heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
    let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
      (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J (f s)) -
      (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from J d.val.value.val) -
      (show StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) from A b.val)
    ∃ (wl : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩)
      (wg : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω),
      (L wg = ∫ x in U, (R x) *
        (show Lp ℝ 2 (volume.restrict U) from wl.value.val) x) ∧
      ∃ P : MvPolynomial (Fin 2) ℝ,
        P.totalDegree ≤ p.val ∧
        (ρ : NVBPlane → ℝ) =ᵐ[volume.restrict t.triangle.closedInterior]
          (fun x => MvPolynomial.eval (fun j => x j) P) ∧
        (show Lp ℝ 2 (volume.restrict U) from wl.value.val) =ᵐ[volume.restrict U]
          (fun x => t.cellBubbleInternal x * ρ x) ∧
        (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from wg.value.val) =ᵐ[
          volume.restrict (Ω : Set NVBPlane)]
          U.indicator (fun x => t.cellBubbleInternal x * ρ x) ∧
        (show Lp NVBPlane 2 (volume.restrict U) from
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ wl) =ᵐ[
          volume.restrict U]
          gradient (fun x => t.cellBubbleInternal x *
            MvPolynomial.eval (fun j => x j) P) ∧
        (show Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) from
          SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg) =ᵐ[
          volume.restrict (Ω : Set NVBPlane)]
          U.indicator (gradient (fun x => t.cellBubbleInternal x *
            MvPolynomial.eval (fun j => x j) P)) ∧
        ∃ C : ℝ, 0 < C ∧
          volume.real t.triangle.closedInterior *
            ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ wl‖ ^ 2
              ≤ C * ‖ρ‖ ^ 2 ∧
          volume.real t.triangle.closedInterior *
            ‖SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg‖ ^ 2
              ≤ C * ‖ρ‖ ^ 2 := by
  intro t U B b d F dT Δ ρ R J A L
  obtain ⟨wl,wg,hval,hgrad,hqual⟩ :=
    planeNVBCellBubble_globalLocalValuePair_internal M p z hz W f s
  refine ⟨wl,wg,?_,hqual⟩
  let μ := volume.restrict U
  let q := (M.cellPolynomialLinear_internal p z hz b).val
  let FF : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := f s
  let DD : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := d.val.value.val
  let VG : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := wg.value.val
  let VL : Lp ℝ 2 μ := wl.value.val
  let GU : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
    SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω b.val
  let GW : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
    SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω wg
  let DL : Lp NVBPlane 2 μ :=
    SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ wl
  have hglob := planeNVBGlobalResidual_action_eq_integrals_internal Ω
    (f s) d.val.value.val b.val wg
  change L wg = (∫ x in (Ω : Set NVBPlane), FF x * VG x) -
    (∫ x in (Ω : Set NVBPlane), DD x * VG x) -
    (∫ x in (Ω : Set NVBPlane), inner ℝ (GU x) (GW x)) at hglob
  have hfv := hval (f s)
  change (∫ x in (Ω : Set NVBPlane), FF x * VG x) =
    (∫ x in U, FF x * VL x) at hfv
  have hdv := hval d.val.value.val
  change (∫ x in (Ω : Set NVBPlane), DD x * VG x) =
    (∫ x in U, DD x * VL x) at hdv
  have hgu := hgrad GU
  change (∫ x in (Ω : Set NVBPlane), inner ℝ (GU x) (GW x)) =
    (∫ x in U, inner ℝ (GU x) (DL x)) at hgu
  have hμ : μ ≤ volume.restrict t.triangle.closedInterior :=
    Measure.restrict_mono_set volume interior_subset
  have hFae : (F : NVBPlane → ℝ) =ᵐ[μ] (FF : NVBPlane → ℝ) :=
    (M.cellL2Restriction_ae_internal z hz (f s)).filter_mono (ae_mono hμ)
  have hdTae : (dT : NVBPlane → ℝ) =ᵐ[μ] (DD : NVBPlane → ℝ) :=
    (M.cellL2Restriction_ae_internal z hz d.val.value.val).filter_mono (ae_mono hμ)
  have hfe := planeNVBCell_FE_gradient_ae_internal M p z hz b
  change (GU : NVBPlane → NVBPlane) =ᵐ[μ]
    TwoDimNVBTriangle.searchCellGradientValueInternal q at hfe
  have hfLocal : (∫ x in U, FF x * VL x) =
      (∫ x in U, F x * VL x) := by
    apply integral_congr_ae
    filter_upwards [hFae] with x hx
    rw [hx]
  have hdLocal : (∫ x in U, DD x * VL x) =
      (∫ x in U, dT x * VL x) := by
    apply integral_congr_ae
    filter_upwards [hdTae] with x hx
    rw [hx]
  have hgLocal : (∫ x in U, inner ℝ (GU x) (DL x)) =
      (∫ x in U, ∑ i : Fin 2,
        (DL x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)) := by
    apply integral_congr_ae
    filter_upwards [hfe] with x hx
    rw [hx]
    simp [TwoDimNVBTriangle.searchCellGradientValueInternal, PiLp.inner_apply]
  have hFint : Integrable (fun x : NVBPlane => F x * VL x) μ :=
    ((Lp.memLp F).mono_measure hμ).integrable_mul (Lp.memLp VL)
  have hdTint : Integrable (fun x : NVBPlane => dT x * VL x) μ :=
    ((Lp.memLp dT).mono_measure hμ).integrable_mul (Lp.memLp VL)
  have hcomb : (∫ x in U, (F x - dT x) * VL x) =
      (∫ x in U, F x * VL x) - (∫ x in U, dT x * VL x) := by
    simp_rw [sub_mul]
    exact integral_sub hFint hdTint
  have hloc := planeNVBCell_actualResidual_pair_internal M p z hz b d (f s) wl
  change (∫ x in U, R x * VL x) =
      (∫ x in U, (F x - dT x) * VL x) -
      (∫ x in U, ∑ i : Fin 2,
        (DL x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)) at hloc
  calc
    L wg = (∫ x in (Ω : Set NVBPlane), FF x * VG x) -
        (∫ x in (Ω : Set NVBPlane), DD x * VG x) -
        (∫ x in (Ω : Set NVBPlane), inner ℝ (GU x) (GW x)) := hglob
    _ = (∫ x in U, FF x * VL x) - (∫ x in U, DD x * VL x) -
        (∫ x in U, inner ℝ (GU x) (DL x)) := by rw [hfv, hdv, hgu]
    _ = (∫ x in U, F x * VL x) - (∫ x in U, dT x * VL x) -
        (∫ x in U, ∑ i : Fin 2,
          (DL x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)) := by
      rw [hfLocal, hdLocal, hgLocal]
    _ = (∫ x in U, (F x - dT x) * VL x) -
        (∫ x in U, ∑ i : Fin 2,
          (DL x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)) := by
      rw [hcomb]
    _ = ∫ x in U, R x * VL x := hloc.symm

end SpaceTimeOptimality.Optimality

