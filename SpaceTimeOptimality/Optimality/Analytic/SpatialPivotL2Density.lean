module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Every smooth compactly supported value belongs to the actual `H₀¹ → L²` image. -/
theorem spatialSmoothGraph_value_mem_valueRange
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (φ : SpatialTestFunction n Ω) :
    (spatialSmoothGraph n Ω φ).1 ∈
      Set.range (spatialH10ValueContinuousInternal n Ω) := by
  have hgraph : spatialSmoothGraph n Ω φ ∈ spatialSmoothGraphClosure n Ω := by
    change spatialSmoothGraph n Ω φ ∈ closure (Set.range (spatialSmoothGraph n Ω))
    exact subset_closure (Set.mem_range_self φ)
  let u : SpatialH10 n Ω :=
    ⟨⟨(spatialSmoothGraph n Ω φ).1,
      ⟨(spatialSmoothGraph n Ω φ).2, hgraph⟩⟩⟩
  refine ⟨u, ?_⟩
  rw [spatialH10ValueContinuousInternal_apply]

/-- Scalar compactly supported smooth tests separate the actual restricted-volume `L²` classes. -/
theorem spatialSmoothGraph_value_separates_l2
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (h : SpatialL2 n Ω)
    (horth : ∀ φ : SpatialTestFunction n Ω,
      inner ℝ h (spatialSmoothGraph n Ω φ).1 = 0) : h = 0 := by
  let E := EuclideanSpace ℝ (Fin n.val)
  let μ : Measure E := volume.restrict (Ω : Set E)
  let h' : Lp ℝ 2 μ := h
  have hlocal : LocallyIntegrable (h' : E → ℝ) μ :=
    (Lp.memLp h').locallyIntegrable (by norm_num)
  have hlocalOn : LocallyIntegrableOn (h' : E → ℝ) (Ω : Set E) μ :=
    hlocal.locallyIntegrableOn _
  have hzero : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) → h' x = 0 := by
    apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocalOn
    intro f hf_diff hf_compact hf_supp
    let φ : SpatialTestFunction n Ω := ⟨f, hf_diff, hf_compact, hf_supp⟩
    let ψ : TestFunction Ω ℝ ⊤ := φ
    have hφ : MemLp (ψ : E → ℝ) 2 μ :=
      ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    have hgraph : (spatialSmoothGraph n Ω φ).1 = hφ.toLp _ := by
      unfold spatialSmoothGraph
      rfl
    have horthφ := horth φ
    rw [hgraph] at horthφ
    change (∫ x, inner ℝ (h' x) ((hφ.toLp _) x) ∂μ) = 0 at horthφ
    calc
      (∫ x, f x • h' x ∂μ) =
          ∫ x, inner ℝ (h' x) ((hφ.toLp _) x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hφ.coeFn_toLp] with x hx
        rw [hx]
        simp [ψ, φ]
      _ = 0 := horthφ
  have hmem : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) :=
    self_mem_ae_restrict Ω.isOpen.measurableSet
  have hzero' : ∀ᵐ x ∂μ, h' x = 0 := by
    filter_upwards [hzero, hmem] with x hx hxm
    exact hx hxm
  change h' = 0
  apply Lp.ext
  filter_upwards [hzero', Lp.coeFn_zero ℝ 2 μ] with x hx hz
  exact hx.trans hz.symm

/-- The source value embedding has dense image in the scalar `L²(Ω)` Hilbert space. -/
theorem spatialH10ValueContinuousInternal_denseRange
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    DenseRange (spatialH10ValueContinuousInternal n Ω) := by
  let K : Submodule ℝ (SpatialL2 n Ω) :=
    (spatialH10ValueContinuousInternal n Ω).toLinearMap.range
  have horth : Kᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro h hh
    have hh' : ∀ φ : SpatialTestFunction n Ω,
        inner ℝ h (spatialSmoothGraph n Ω φ).1 = 0 := by
      intro φ
      obtain ⟨u, hu⟩ := spatialSmoothGraph_value_mem_valueRange n Ω φ
      apply (K.mem_orthogonal' h).mp hh _
      exact ⟨u, hu⟩
    exact spatialSmoothGraph_value_separates_l2 n Ω h hh'
  have hclose : K.topologicalClosure = ⊤ := by
    rw [← K.orthogonal_orthogonal_eq_closure, horth,
      Submodule.bot_orthogonal_eq_top]
  change Dense (Set.range (spatialH10ValueContinuousInternal n Ω))
  rw [dense_iff_closure_eq]
  have hrange : (K : Set (SpatialL2 n Ω)) =
      Set.range (spatialH10ValueContinuousInternal n Ω) := by rfl
  rw [← hrange, ← Submodule.topologicalClosure_coe]
  exact congrArg (fun L : Submodule ℝ (SpatialL2 n Ω) => (L : Set (SpatialL2 n Ω))) hclose

/-- The source `H → V*` pivot is injective because test values are dense in `H`. -/
theorem spatialGelfandPivotCLMInternal_injective
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    Function.Injective (spatialGelfandPivotCLMInternal n Ω) := by
  intro h₁ h₂ heq
  apply (spatialH10ValueContinuousInternal_denseRange n Ω).eq_of_inner_left (𝕜 := ℝ)
  intro u
  rw [spatialH10ValueContinuousInternal_apply]
  calc
    inner ℝ h₁ u.value.val =
        (show SpatialH10 n Ω →L[ℝ] ℝ from
          spatialGelfandPivotCLMInternal n Ω h₁) u :=
      (spatialGelfandPivotCLMInternal_apply_apply n Ω h₁ u).symm
    _ = (show SpatialH10 n Ω →L[ℝ] ℝ from
          spatialGelfandPivotCLMInternal n Ω h₂) u := by rw [heq]
    _ = inner ℝ h₂ u.value.val :=
      spatialGelfandPivotCLMInternal_apply_apply n Ω h₂ u

end SpaceTimeOptimality.Optimality
