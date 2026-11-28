module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalComparisonDensityInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10IntervalCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatZeroWeakDerivativeConstantInternal

/-! Real interval derivatives of smooth tests are realized by the actual
zero-boundary Sobolev graph in the physical Euclidean domain. -/

public section

open TopologicalSpace MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- Every scalar smooth compact-support test on the physical open
interval is the coordinate pullback of a genuine smooth spatial
Sobolev element, with the indicated derivative almost everywhere. -/
theorem SpatialInterval.dirichletSmoothTestDerivative_internal (D : SpatialInterval)
    [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (φ : TestFunction (⟨Ioo D.left D.right,isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    ∃ u : SpatialH10 n₁ D.openDomain,
      ⇑(D.coordinatePullbackInternal (oneDimSearchGlobalGradientInternal u)) =ᵐ[volume.restrict (Ioo D.left D.right)] deriv (φ : ℝ→ℝ) := by
  let e : X₁ ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let ψ : TestFunction D.openDomain ℝ ⊤ := ⟨fun x => φ (e x),φ.contDiff.comp e.contDiff,
    φ.hasCompactSupport.comp_homeomorph e.toHomeomorph,by
      intro x hx
      exact φ.tsupport_subset ((tsupport_comp_subset_preimage (f:=e) (g:=(φ : ℝ→ℝ)) e.continuous) hx)⟩
  let Z := spatialSmoothGraph n₁ D.openDomain ψ
  have hZ : Z∈spatialSmoothGraphClosure n₁ D.openDomain := subset_closure (Set.mem_range_self ψ)
  let u : SpatialH10 n₁ D.openDomain := ⟨⟨Z.1,Z.2,hZ⟩⟩
  have hgZ : Z.2=u.gradient n₁ D.openDomain :=
    (SpatialH10.mem_graph_iff_eq_gradient n₁ D.openDomain u _).mp hZ
  have hgrad : ⇑(show Lp X₁ 2 (volume.restrict (D.openDomain : Set X₁)) from u.gradient n₁ D.openDomain) =ᵐ[volume.restrict (D.openDomain : Set X₁)]
      fun x => gradient (ψ : X₁→ℝ) x := by
    rw [← hgZ]
    have hc : Continuous (fun x => gradient (ψ : X₁→ℝ) x) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ X₁).symm.continuous.comp (ψ.contDiff.continuous_fderiv (by simp))
    have hcompact : HasCompactSupport (fun x => gradient (ψ : X₁→ℝ) x) := by
      unfold gradient
      exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
    exact (hc.memLp_of_hasCompactSupport hcompact (μ:=volume.restrict (D.openDomain : Set X₁)) (p:=2)).coeFn_toLp
  have hd (x : X₁) : gradient (ψ : X₁→ℝ) x 0=deriv (φ : ℝ→ℝ) (x 0) := by
    have hcomp := fderiv_comp (x:=x) (φ.contDiff.differentiable (by simp) (e x)) e.differentiableAt
    have he : fderiv ℝ (e : X₁→ℝ) x=e := e.hasFDerivAt.fderiv
    have heval : fderiv ℝ (ψ : X₁→ℝ) x (EuclideanSpace.single 0 1) = deriv (φ : ℝ→ℝ) (x 0) := by
      change (fderiv ℝ ((φ : ℝ→ℝ) ∘ e) x) _=_
      rw [hcomp,he]
      simp [e,EuclideanSpace.single]
    simpa only [← inner_gradient_left,EuclideanSpace.inner_single_right,RCLike.star_def,
      conj_trivial,one_mul,mul_one] using heval
  let C := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 1 => ℝ) 0
  have he : ⇑(show Lp ℝ 2 (volume.restrict (D.openDomain : Set X₁)) from oneDimSearchGlobalGradientInternal u) =ᵐ[volume.restrict (D.openDomain : Set X₁)]
       fun x => deriv (φ : ℝ→ℝ) (x 0) := by
    change C.compLp (oneDimGradientCLM_internal D u) =ᵐ[_] _
    rw [oneDimGradientCLM_internal_apply]
    filter_upwards [C.coeFn_compLp (u.gradient n₁ D.openDomain),hgrad] with x h1 h2
    exact h1.trans ((congrArg (fun y : X₁ => y 0) h2).trans (hd x))
  refine ⟨u,(D.coordinatePullback_ae_internal _).trans ?_⟩
  filter_upwards [D.coordinate_measurePreserving_internal.quasiMeasurePreserving.ae he] with t ht
  simpa [EuclideanSpace.single] using ht

end SpaceTimeOptimality.Optimality
