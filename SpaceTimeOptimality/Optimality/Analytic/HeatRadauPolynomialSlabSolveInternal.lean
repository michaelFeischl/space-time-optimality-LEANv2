module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauHomogeneousPolynomialSolveInternal

/-! Dimension-independent physical Radau slab solve with a prescribed
incoming value, including a possibly smaller outgoing finite element space. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))

/-- The physical nodal residual as a linear function of the trial
polynomial, tested against one actual Sobolev value. -/
noncomputable def heatRadauPolynomialResidualLinearInternal (t : ℝ) (v : SpatialH10 n Ω)
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    PolynomialModule ℝ (SpatialH10 n Ω) →ₗ[ℝ] ℝ :=
  let mass := spatialH10ValueLinear n Ω
  let stiffness := spatialH10GradientLinear n Ω
  let dt := heatRadauDerivativeEvalLinearInternal (Z := SpatialH10 n Ω) t
  let ev := PolynomialModule.eval t
  (innerSL ℝ (mass v)).toLinearMap.comp (mass.comp dt) +
    (innerSL ℝ (stiffness v)).toLinearMap.comp (stiffness.comp ev)

theorem heatRadauPolynomialResidualLinear_apply_internal (t : ℝ) (v : SpatialH10 n Ω)
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (P : PolynomialModule ℝ (SpatialH10 n Ω)) :
    heatRadauPolynomialResidualLinearInternal n Ω t v P =
      inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)).value.val v.value.val +
      inner ℝ (SpatialH10.gradient n Ω (PolynomialModule.eval t P)) (SpatialH10.gradient n Ω v) := by
  change inner ℝ v.value.val (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)).value.val +
    inner ℝ (SpatialH10.gradient n Ω v) (SpatialH10.gradient n Ω (PolynomialModule.eval t P)) = _
  exact congrArg₂ (·+·) (real_inner_comm ..) (real_inner_comm ..)

/-- Existence and uniqueness of the actual degree-k polynomial on a slab
with any incoming value and nodal right-hand sides. At each node both
the trial value and the tests use the specified finite element space. -/
theorem HeatRightRadauRuleInternal.polynomialSlab_existsUnique_internal
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b} (R : HeatRightRadauRuleInternal k hk a b hab)
    (E : Fin k → Submodule ℝ (SpatialH10 n Ω)) (hfin : ∀ l, FiniteDimensional ℝ (E l))
    (x : SpatialH10 n Ω) (g : (l : Fin k) → Module.Dual ℝ (E l)) :
    ∃! P : PolynomialModule ℝ (SpatialH10 n Ω), (∀ m, k < m → P.coeff m = 0) ∧
      PolynomialModule.eval a P = x ∧ (∀ l, PolynomialModule.eval (R.node l) P ∈ E l) ∧
      ∀ l (v : E l), heatRadauPolynomialResidualLinearInternal n Ω (R.node l) v.val P = g l v := by
  have hnot : a ∉ range R.node := by
    rintro ⟨l,hl⟩
    exact (R.first_gt_left.trans_le (R.strictMono_node.monotone (show (⟨0,by omega⟩ : Fin k) ≤ l from Nat.zero_le _))).ne' hl
  let nodes : Fin (k+1) → ℝ := Fin.cons a R.node
  let data : Fin (k+1) → SpatialH10 n Ω := Fin.cons x (fun _ : Fin k => (0 : SpatialH10 n Ω))
  let A := heatPolynomialFiniteNodeInterpolationLinearInternal nodes (Fin.cons_injective_of_injective hnot R.strictMono_node.injective) data
  have hA := heatPolynomialFiniteNodeInterpolationLinearInternal_spec nodes (Fin.cons_injective_of_injective hnot R.strictMono_node.injective) data
  have ha : PolynomialModule.eval a A = x := hA.2 0
  have hv (l : Fin k) : PolynomialModule.eval (R.node l) A = 0 := hA.2 l.succ
  let mass := spatialH10ValueLinear n Ω
  let d l := mass (PolynomialModule.eval (R.node l) (heatPolynomialModuleDerivativeInternal A))
  let base (l : Fin k) := (innerSL ℝ (d l)).toLinearMap.comp (mass.comp (E l).subtype)
  have hb (l : Fin k) (v : E l) : heatRadauPolynomialResidualLinearInternal n Ω (R.node l) v.val A = base l v := by
    rw [heatRadauPolynomialResidualLinear_apply_internal,hv]
    change _ + inner ℝ (spatialH10GradientLinear n Ω 0) _ = _
    rw [map_zero,inner_zero_left,add_zero]
    rfl
  obtain ⟨Q,⟨hqdeg,hql,hqs,hres⟩,huniq⟩ := R.homogeneousPolynomial_existsUnique_internal n Ω E hfin (g-base)
  refine ⟨A+Q,⟨?_,?_,?_,?_⟩,?_⟩
  · intro m hm
    change A.coeff m + Q.coeff m = 0
    rw [show A.coeff m=0 from hA.1 m hm,hqdeg m hm,add_zero]
  · rw [map_add,ha,hql,add_zero]
  · intro l
    rw [map_add,hv,zero_add]
    exact hqs l
  · intro l v
    have he := hres l v
    rw [← heatRadauPolynomialResidualLinear_apply_internal] at he
    rw [map_add,hb,he]
    change base l v+(g l v-base l v)=_
    abel
  · rintro P ⟨hdeg,hleft,hs,hform⟩
    have he : P-A=Q := by
      apply huniq
      refine ⟨?_,?_,?_,?_⟩
      · intro m hm
        change P.coeff m-A.coeff m=0
        rw [hdeg m hm,show A.coeff m=0 from hA.1 m hm,sub_self]
      · rw [map_sub,hleft,ha,sub_self]
      · intro l
        rw [map_sub,hv,sub_zero]
        exact hs l
      · intro l v
        rw [← heatRadauPolynomialResidualLinear_apply_internal,map_sub,hform,hb]
        rfl
    rw [← he]
    abel

end SpaceTimeOptimality.Optimality
