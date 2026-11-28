module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphClosure
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellLocalIBPInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialVolumeInternal
public import Mathlib.Analysis.InnerProductSpace.Continuous

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- An identity between the value and weak-gradient L² pairings that holds on
every compact smooth test persists on the genuine H₀¹ graph closure. -/
theorem planeNVBCell_pairing_of_smooth_tests_internal
    (Ω : Opens NVBPlane)
    (F : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (G : SpatialVectorL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (h : ∀ φ : SpatialTestFunction ⟨2, Nat.zero_lt_succ 1⟩ Ω,
      inner ℝ (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω φ).1 F =
        -inner ℝ (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω φ).2 G)
    (w : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
    inner ℝ w.value.val F = -inner ℝ (SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω w) G := by
  let Z := SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω × SpatialVectorL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω
  let E : Set Z := {z | inner ℝ z.1 F = -inner ℝ z.2 G}
  have hclosed : IsClosed E := by
    exact isClosed_eq (continuous_fst.inner continuous_const)
      ((continuous_snd.inner continuous_const).neg)
  have hsub : Set.range (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω) ⊆ E := by
    rintro z ⟨φ, rfl⟩
    exact h φ
  have hgraph : (w.value.val, SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω w) ∈
      spatialSmoothGraphClosure ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
    (SpatialH10.mem_graph_iff_eq_gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω w _).2 rfl
  exact closure_minimal hsub hclosed hgraph

private theorem cell_singlePolynomial_memLp (t : TwoDimNVBTriangle)
    (q : MvPolynomial (Fin 2) ℝ) (i : Fin 2) :
    MemLp (fun x : NVBPlane =>
      MvPolynomial.eval (fun j => x j) q • (EuclideanSpace.single i (1:ℝ) : NVBPlane)) 2
      (volume.restrict (interior t.triangle.closedInterior)) := by
  let K := t.triangle.closedInterior
  let μ := volume.restrict (interior K)
  let Q := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q
  have hμ : μ ≤ volume.restrict K := Measure.restrict_mono_set volume interior_subset
  have hQ : MemLp Q 2 μ :=
    (heatSimplexPolynomial_memLp_internal 2 t.triangle q).mono_measure hμ
  let A : ℝ →L[ℝ] NVBPlane :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1:ℝ) : NVBPlane)
  change MemLp (fun x => A (Q x)) 2 μ
  exact A.comp_memLp' hQ

/-- Integration by parts on the actual open triangle for every genuine
Dirichlet Sobolev test, with the coordinate weak gradient and the physical
polynomial partial derivative. -/
theorem planeNVBCell_polynomial_coordinate_weakIBP_internal
    (t : TwoDimNVBTriangle) (q : MvPolynomial (Fin 2) ℝ) (i : Fin 2)
    (w : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩
      ⟨interior t.triangle.closedInterior, isOpen_interior⟩) :
    let U := interior t.triangle.closedInterior
    let Q := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q
    let D := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q)
    let V : Lp ℝ 2 (volume.restrict U) := w.value.val
    let GG : Lp NVBPlane 2 (volume.restrict U) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ w
    (∫ x in U, (GG x) i * Q x) = -(∫ x in U, V x * D x) := by
  intro U Q D V GG
  let Ω : Opens NVBPlane := ⟨U, isOpen_interior⟩
  let μ := volume.restrict U
  let e : NVBPlane := EuclideanSpace.single i (1:ℝ)
  let Gf := fun x : NVBPlane => Q x • e
  have hμ : μ ≤ volume.restrict t.triangle.closedInterior :=
    Measure.restrict_mono_set volume interior_subset
  have hD : MemLp D 2 μ :=
    (heatSimplexPolynomial_memLp_internal 2 t.triangle (MvPolynomial.pderiv i q)).mono_measure hμ
  have hG : MemLp Gf 2 μ := cell_singlePolynomial_memLp t q i
  let F : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω := hD.toLp D
  let H : SpatialVectorL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω := hG.toLp Gf
  have hsmooth (φ : SpatialTestFunction ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
      inner ℝ (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω φ).1 F =
        -inner ℝ (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω φ).2 H := by
    let ψ : TestFunction Ω ℝ ⊤ := φ
    have hψ : MemLp (ψ : NVBPlane → ℝ) 2 μ :=
      ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    have hgradcont : Continuous (fun x => gradient (ψ : NVBPlane → ℝ) x) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp
        (ψ.contDiff.continuous_fderiv (by simp))
    have hgradcompact : HasCompactSupport (fun x => gradient (ψ : NVBPlane → ℝ) x) := by
      unfold gradient
      exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
    have hgrad : MemLp (fun x => gradient (ψ : NVBPlane → ℝ) x) 2 μ :=
      hgradcont.memLp_of_hasCompactSupport hgradcompact
    have ev : (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω φ).1 = hψ.toLp _ := rfl
    have eg : (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω φ).2 =
        hgrad.toLp _ := rfl
    have hibp := planeNVBSearchCellPolynomialIBP_internal q U ψ ψ.contDiff
      ψ.hasCompactSupport ψ.tsupport_subset i
    have hder (x : NVBPlane) :
        fderiv ℝ (ψ : NVBPlane → ℝ) x e = (gradient (ψ : NVBPlane → ℝ) x) i := by
      simp [e, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    have hv : inner ℝ (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω φ).1 F =
        ∫ x in U, ψ x * D x := by
      rw [ev]
      change (∫ x, inner ℝ ((hψ.toLp _) x) ((hD.toLp _) x) ∂μ) = _
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp, hD.coeFn_toLp] with x hx hy
      rw [hx, hy, Real.inner_apply]
    have hg : inner ℝ (spatialSmoothGraph ⟨2, Nat.zero_lt_succ 1⟩ Ω φ).2 H =
        ∫ x in U, Q x * (gradient (ψ : NVBPlane → ℝ) x) i := by
      rw [eg]
      change (∫ x, inner ℝ ((hgrad.toLp _) x) ((hG.toLp _) x) ∂μ) = _
      apply integral_congr_ae
      filter_upwards [hgrad.coeFn_toLp, hG.coeFn_toLp] with x hx hy
      rw [hx, hy]
      simp [Gf, e, inner_smul_right, EuclideanSpace.inner_single_right,
        -inner_gradient_left]
    rw [hv, hg]
    change (∫ x in U, Q x * fderiv ℝ (ψ : NVBPlane → ℝ) x e) =
      -(∫ x in U, D x * ψ x) at hibp
    simp_rw [hder] at hibp
    have he : (∫ x in U, D x * ψ x) = ∫ x in U, ψ x * D x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => mul_comm _ _
    rw [he] at hibp
    linarith only [hibp]
  have hp := planeNVBCell_pairing_of_smooth_tests_internal Ω F H hsmooth w
  have hv : inner ℝ w.value.val F = ∫ x in U, V x * D x := by
    change (∫ x, inner ℝ (V x) ((hD.toLp _) x) ∂μ) = _
    apply integral_congr_ae
    filter_upwards [hD.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply]
  have hg : inner ℝ (SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω w) H =
      ∫ x in U, (GG x) i * Q x := by
    change (∫ x, inner ℝ (GG x) ((hG.toLp _) x) ∂μ) = _
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with x hx
    rw [hx]
    simp [Gf, e, inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
  rw [hv, hg] at hp
  linarith only [hp]

end SpaceTimeOptimality.Optimality

