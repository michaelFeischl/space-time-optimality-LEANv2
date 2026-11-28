module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationTestsInternal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The real-coordinate gradients of genuine H¹₀ functions contain
every square-integrable mean-zero derivative on a physical interval. -/

public section

open TopologicalSpace MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- The scalar-coordinate weak derivative preserves the physical
Sobolev norm in dimension one. -/
theorem SpatialInterval.dirichletCoordinateGradient_norm_internal (D : SpatialInterval)
    [Fact (Bornology.IsBounded (D.openDomain : Set X₁))] (u : SpatialH10 n₁ D.openDomain) :
    ‖D.coordinatePullbackInternal (oneDimSearchGlobalGradientInternal u)‖=‖u‖ := by
  apply ((D.coordinatePullbackInternal (E:=ℝ)).norm_map (oneDimSearchGlobalGradientInternal u)).trans
  rw [spatialH10_norm_eq_gradientNorm,SpatialH10.gradientNorm]
  let C := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 1 => ℝ) 0
  change ‖C.compLp (oneDimGradientCLM_internal D u)‖=‖u.gradient n₁ D.openDomain‖
  rw [oneDimGradientCLM_internal_apply]
  have h : ∀ᵐ x ∂(volume.restrict (D.openDomain : Set X₁)),
      ‖C.compLp (u.gradient n₁ D.openDomain) x‖=‖(show Lp X₁ 2 (volume.restrict (D.openDomain : Set X₁)) from u.gradient n₁ D.openDomain) x‖ := by
    filter_upwards [C.coeFn_compLp (u.gradient n₁ D.openDomain)] with x hx
    rw [hx]
    exact oneDimSearch_gradient_coordinate_norm_internal _
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

/-- Every mean-zero L² derivative on an interval is the genuine weak
spatial derivative of an element of the nominal H¹₀ carrier. -/
theorem SpatialInterval.dirichletCoordinateGradient_exists_internal (D : SpatialInterval)
    [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (g : Lp ℝ 2 (volume.restrict (Ioo D.left D.right)))
    (hmean : (∫ t in Ioo D.left D.right,g t)=0) :
    ∃ u : SpatialH10 n₁ D.openDomain,D.coordinatePullbackInternal (oneDimSearchGlobalGradientInternal u)=g := by
  let μ := volume.restrict (Ioo D.left D.right)
  let A : SpatialH10 n₁ D.openDomain →L[ℝ] Lp ℝ 2 μ :=
    (D.coordinatePullbackInternal (E:=ℝ)).toContinuousLinearMap.comp (oneDimSearchGlobalGradientInternal (domain:=D))
  let S := LinearMap.range A.toLinearMap
  have hu : AntilipschitzWith 1 A := A.antilipschitz_of_bound (fun u => by
    rw [NNReal.coe_one,one_mul]
    exact (D.dirichletCoordinateGradient_norm_internal u).ge)
  have hclosed : IsClosed (S : Set (Lp ℝ 2 μ)) := hu.isClosed_range A.uniformContinuous
  letI : CompleteSpace S := hclosed.completeSpace_coe
  change g∈S
  rw [← S.orthogonal_orthogonal]
  apply (Sᗮ.mem_orthogonal g).mpr
  intro y hy
  have hytest (φ : TestFunction (⟨Ioo D.left D.right,isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
      (∫ t,deriv φ t • y t ∂μ)=0 := by
    obtain ⟨u,hu⟩ := D.dirichletSmoothTestDerivative_internal φ
    have h := (S.mem_orthogonal y).mp hy (A u) ⟨u,rfl⟩
    rw [L2.inner_def] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hu] with t ht
    change deriv φ t*y t=inner ℝ (D.coordinatePullbackInternal (oneDimSearchGlobalGradientInternal u) t) (y t)
    rw [ht]
    simp [mul_comm]
  have hyint : Integrable y μ := memLp_one_iff_integrable.mp ((Lp.memLp y).mono_exponent (by norm_num : (1:ENNReal)≤2))
  obtain ⟨d,hd⟩ := heatZeroWeakDerivativeConstantInternal D.left D.right D.left_lt_right y hyint hytest
  rw [L2.inner_def]
  calc
    _ = ∫ t,d*g t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hd] with t ht
      simp [ht,mul_comm]
    _ = 0 := by rw [integral_const_mul,hmean,mul_zero]

end SpaceTimeOptimality.Optimality
