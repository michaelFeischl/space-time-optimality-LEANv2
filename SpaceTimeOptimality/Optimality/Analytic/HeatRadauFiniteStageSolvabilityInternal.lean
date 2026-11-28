module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauSpatialSlabKernelInternal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite-dimensional solvability of the actual Hilbert-valued Radau stage
system, conditional only on a stage-reconstructing polynomial linear map. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Evaluation of the coefficientwise time derivative is linear in the
polynomial, as follows from uniqueness of derivatives. -/
@[expose] noncomputable def heatRadauDerivativeEvalLinearInternal
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (t : ℝ) :
    PolynomialModule ℝ Z →ₗ[ℝ] Z where
  toFun P := PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)
  map_add' P S := by
    apply (heatPolynomialModule_hasDerivAt_eval_internal (P + S) t).unique
    change HasDerivAt (fun r => PolynomialModule.eval r (P + S)) _ t
    simp only [map_add]
    exact (heatPolynomialModule_hasDerivAt_eval_internal P t).add
      (heatPolynomialModule_hasDerivAt_eval_internal S t)
  map_smul' c P := by
    apply (heatPolynomialModule_hasDerivAt_eval_internal (c • P) t).unique
    change HasDerivAt (fun r => PolynomialModule.eval r (c • P)) _ t
    simp only [map_smul]
    exact (heatPolynomialModule_hasDerivAt_eval_internal P t).const_smul c

/-- The genuine stage mass-plus-stiffness system, as a linear map from
stage values to the product of stage duals. -/
private noncomputable def heatRadauStageOperator
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b}
    (R : HeatRightRadauRuleInternal k hk a b hab)
    (E : Fin k → Submodule ℝ (SpatialH10 n Ω))
    (K : ((l : Fin k) → E l) →ₗ[ℝ] PolynomialModule ℝ (SpatialH10 n Ω)) :
    ((l : Fin k) → E l) →ₗ[ℝ] ((l : Fin k) → Module.Dual ℝ (E l)) := by
  let L := spatialH10ValueLinear n Ω
  let A := spatialH10GradientLinear n Ω
  let stage (l : Fin k) :
      ((i : Fin k) → E i) →ₗ[ℝ] Module.Dual ℝ (E l) := by
    let d := (heatRadauDerivativeEvalLinearInternal (Z := SpatialH10 n Ω) (R.node l)).comp K
    let e := (PolynomialModule.eval (R.node l)).comp K
    let α := L.comp d
    let β := A.comp e
    let μ := L.comp (E l).subtype
    let ν := A.comp (E l).subtype
    refine {
      toFun := fun x => {
        toFun := fun v => inner ℝ (α x) (μ v) + inner ℝ (β x) (ν v)
        map_add' := by
          intro v w
          simp only [map_add, inner_add_right]
          abel
        map_smul' := by
          intro c v
          simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
          ring
      }
      map_add' := by
        intro x y
        ext v
        simp only [map_add, inner_add_left, LinearMap.add_apply]
        change inner ℝ (α x) (μ v) + inner ℝ (α y) (μ v) +
            (inner ℝ (β x) (ν v) + inner ℝ (β y) (ν v)) =
          (inner ℝ (α x) (μ v) + inner ℝ (β x) (ν v)) +
            (inner ℝ (α y) (μ v) + inner ℝ (β y) (ν v))
        abel
      map_smul' := by
        intro c x
        ext v
        simp only [map_smul, real_inner_smul_left, LinearMap.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        change c * inner ℝ (α x) (μ v) + c * inner ℝ (β x) (ν v) =
          c * (inner ℝ (α x) (μ v) + inner ℝ (β x) (ν v))
        ring
    }
  exact LinearMap.pi stage

private theorem heatRadauStageOperator_apply
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b}
    (R : HeatRightRadauRuleInternal k hk a b hab)
    (E : Fin k → Submodule ℝ (SpatialH10 n Ω))
    (K : ((l : Fin k) → E l) →ₗ[ℝ] PolynomialModule ℝ (SpatialH10 n Ω))
    (x : (l : Fin k) → E l) (l : Fin k) (v : E l) :
    ((heatRadauStageOperator n Ω R E K x) l) v =
      inner ℝ
        (spatialH10ValueLinear n Ω
          (PolynomialModule.eval (R.node l) (heatPolynomialModuleDerivativeInternal (K x))))
        (spatialH10ValueLinear n Ω v.val) +
      inner ℝ
        (spatialH10GradientLinear n Ω (PolynomialModule.eval (R.node l) (K x)))
        (spatialH10GradientLinear n Ω v.val) := by
  rfl

/-- The physical Radau energy identity makes the stage operator injective
when `K` genuinely reconstructs the zero-incoming degree-`≤k` polynomial. -/
private theorem heatRadauStageOperator_injective
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b}
    (R : HeatRightRadauRuleInternal k hk a b hab)
    (E : Fin k → Submodule ℝ (SpatialH10 n Ω))
    (K : ((l : Fin k) → E l) →ₗ[ℝ] PolynomialModule ℝ (SpatialH10 n Ω))
    (hdegree : ∀ x m, k < m → (K x).coeff m = 0)
    (hleft : ∀ x, PolynomialModule.eval a (K x) = 0)
    (hstage : ∀ x l, PolynomialModule.eval (R.node l) (K x) = (x l).val) :
    Function.Injective (heatRadauStageOperator n Ω R E K) := by
  let F := heatRadauStageOperator n Ω R E K
  have hkernel (z : (l : Fin k) → E l) (hz : F z = 0) : z = 0 := by
    have hnodes (l : Fin k) :
        inner ℝ
          (PolynomialModule.eval (R.node l) (heatPolynomialModuleDerivativeInternal (K z))).value.val
          (PolynomialModule.eval (R.node l) (K z)).value.val +
          ‖SpatialH10.gradient n Ω (PolynomialModule.eval (R.node l) (K z))‖ ^ 2 = 0 := by
      have h := congrArg (fun f : (i : Fin k) → Module.Dual ℝ (E i) => (f l) (z l)) hz
      rw [show F = heatRadauStageOperator n Ω R E K from rfl,
        heatRadauStageOperator_apply, hstage z l] at h
      rw [hstage z l]
      simpa only [Pi.zero_apply, LinearMap.zero_apply,
        spatialH10ValueLinear_apply, spatialH10GradientLinear_apply,
        real_inner_self_eq_norm_sq] using h
    have hK : K z = 0 :=
      R.spatialPolynomial_eq_zero_of_homogeneous_stages n Ω (K z)
        (hdegree z) (hleft z) hnodes
    funext l
    apply Subtype.ext
    have hv := congrArg (fun P : PolynomialModule ℝ (SpatialH10 n Ω) =>
      PolynomialModule.eval (R.node l) P) hK
    rw [hstage z l, map_zero] at hv
    exact hv
  intro x y hxy
  have hzero : F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hkernel (x - y) hzero)

/-- Every finite family of physical Radau stage loads has exactly one stage
vector when `K` linearly reconstructs the actual zero-incoming polynomial
from its stage values. The conclusion is the tested mass-plus-stiffness
system, with arbitrary linear right-hand sides on each actual stage space. -/
theorem HeatRightRadauRuleInternal.stageSystem_existsUnique_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b}
    (R : HeatRightRadauRuleInternal k hk a b hab)
    (E : Fin k → Submodule ℝ (SpatialH10 n Ω))
    (hfin : ∀ l, FiniteDimensional ℝ (E l))
    (K : ((l : Fin k) → E l) →ₗ[ℝ] PolynomialModule ℝ (SpatialH10 n Ω))
    (hdegree : ∀ x m, k < m → (K x).coeff m = 0)
    (hleft : ∀ x, PolynomialModule.eval a (K x) = 0)
    (hstage : ∀ x l, PolynomialModule.eval (R.node l) (K x) = (x l).val)
    (g : (l : Fin k) → Module.Dual ℝ (E l)) :
    ∃! x : (l : Fin k) → E l,
      ∀ (l : Fin k) (v : E l),
        inner ℝ
          (PolynomialModule.eval (R.node l)
            (heatPolynomialModuleDerivativeInternal (K x))).value.val
          v.val.value.val +
        inner ℝ
          (SpatialH10.gradient n Ω (PolynomialModule.eval (R.node l) (K x)))
          (SpatialH10.gradient n Ω v.val) = g l v := by
  letI : ∀ l, FiniteDimensional ℝ (E l) := hfin
  letI : FiniteDimensional ℝ ((l : Fin k) → E l) := inferInstance
  letI : ∀ l, FiniteDimensional ℝ (Module.Dual ℝ (E l)) := fun _ => inferInstance
  letI : FiniteDimensional ℝ ((l : Fin k) → Module.Dual ℝ (E l)) := inferInstance
  let F := heatRadauStageOperator n Ω R E K
  have hdim : Module.finrank ℝ ((l : Fin k) → E l) =
      Module.finrank ℝ ((l : Fin k) → Module.Dual ℝ (E l)) := by
    simp only [Module.finrank_pi_fintype, Subspace.dual_finrank_eq]
  have hinj : Function.Injective F :=
    heatRadauStageOperator_injective n Ω R E K hdegree hleft hstage
  have hsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  have htest (x : (l : Fin k) → E l) :
      (∀ (l : Fin k) (v : E l),
        inner ℝ
          (PolynomialModule.eval (R.node l)
            (heatPolynomialModuleDerivativeInternal (K x))).value.val
          v.val.value.val +
        inner ℝ
          (SpatialH10.gradient n Ω (PolynomialModule.eval (R.node l) (K x)))
          (SpatialH10.gradient n Ω v.val) = g l v) ↔ F x = g := by
    constructor
    · intro h
      funext l
      ext v
      simpa only [F, heatRadauStageOperator_apply,
        spatialH10ValueLinear_apply, spatialH10GradientLinear_apply] using h l v
    · intro h l v
      have hv := congrArg (fun f : (i : Fin k) → Module.Dual ℝ (E i) => (f l) v) h
      simpa only [F, heatRadauStageOperator_apply,
        spatialH10ValueLinear_apply, spatialH10GradientLinear_apply] using hv
  obtain ⟨x, hx⟩ := hsurj g
  refine ⟨x, (htest x).mpr hx, ?_⟩
  intro y hy
  exact hinj ((htest y).mp hy |>.trans hx.symm)

end SpaceTimeOptimality.Optimality
