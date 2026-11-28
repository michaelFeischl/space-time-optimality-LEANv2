module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauFiniteStageSolvabilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialFiniteNodeInterpolationLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal

/-! A physical zero-incoming Radau polynomial with finite element stages in
any spatial dimension. The stage subspaces may shrink at the outgoing node. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- On a slab, all finite stage spaces, including the outgoing space, may
be specified separately. The mass and stiffness pairings determine one
polynomial with zero incoming trace. -/
theorem HeatRightRadauRuleInternal.homogeneousPolynomial_existsUnique_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b} (R : HeatRightRadauRuleInternal k hk a b hab)
    (E : Fin k → Submodule ℝ (SpatialH10 n Ω)) (hfin : ∀ l, FiniteDimensional ℝ (E l))
    (g : (l : Fin k) → Module.Dual ℝ (E l)) :
    ∃! P : PolynomialModule ℝ (SpatialH10 n Ω), (∀ m, k < m → P.coeff m = 0) ∧
      PolynomialModule.eval a P = 0 ∧ (∀ l, PolynomialModule.eval (R.node l) P ∈ E l) ∧
      ∀ l (v : E l),
        inner ℝ (PolynomialModule.eval (R.node l) (heatPolynomialModuleDerivativeInternal P)).value.val v.val.value.val +
        inner ℝ (SpatialH10.gradient n Ω (PolynomialModule.eval (R.node l) P))
          (SpatialH10.gradient n Ω v.val) = g l v := by
  let Z := SpatialH10 n Ω
  have hnot : a ∉ range R.node := by
    rintro ⟨l,hl⟩
    exact (R.first_gt_left.trans_le (R.strictMono_node.monotone (show (⟨0,by omega⟩ : Fin k) ≤ l from Nat.zero_le _))).ne' hl
  let V : ((l : Fin k) → E l) →ₗ[ℝ] (Fin k → Z) := LinearMap.pi (fun l => (E l).subtype.comp (LinearMap.proj l))
  let K := (heatPolynomialFiniteNodeZeroIncomingLinearInternal a R.node hnot R.strictMono_node.injective).comp V
  have spec (x : (l : Fin k) → E l) := heatPolynomialFiniteNodeZeroIncomingLinearInternal_spec
    a R.node hnot R.strictMono_node.injective (V x)
  have ht (x : (l : Fin k) → E l) (l) : PolynomialModule.eval (R.node l) (K x) = (x l).val := (spec x).2.2 l
  obtain ⟨x,hx,huniq⟩ := R.stageSystem_existsUnique_internal n Ω E hfin K
    (fun x => (spec x).1) (fun x => (spec x).2.1) ht g
  refine ⟨K x,⟨(spec x).1,(spec x).2.1,fun l => (ht x l) ▸ (x l).property,hx⟩,?_⟩
  rintro P ⟨hdeg,hleft,hP,hweak⟩
  let y (l : Fin k) : E l := ⟨PolynomialModule.eval (R.node l) P,hP l⟩
  have he : P = K y := by
    apply heatPolynomialModule_eq_of_fin_nodes_internal (Fin.cons a R.node)
      (Fin.cons_injective_of_injective hnot R.strictMono_node.injective) _ _ hdeg (spec y).1
    intro l
    cases l using Fin.cases with
    | zero => exact hleft.trans (spec y).2.1.symm
    | succ l => exact (ht y l).symm
  have hy : y = x := huniq y (by simpa only [← he] using hweak)
  exact he.trans (congrArg K hy)

/-- A polynomial with incoming value and all Radau stages in the active
finite element space lies in that same space at every intermediate time. -/
theorem HeatRightRadauRuleInternal.polynomial_eval_mem_of_stage_mem_internal
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b} (R : HeatRightRadauRuleInternal k hk a b hab)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Submodule ℝ V)
    (P : PolynomialModule ℝ V) (hdeg : ∀ m, k < m → P.coeff m = 0)
    (hin : PolynomialModule.eval a P ∈ S) (hs : ∀ l, PolynomialModule.eval (R.node l) P ∈ S) :
    ∀ t : ℝ, PolynomialModule.eval t P ∈ S := by
  have hnot : a ∉ range R.node := by
    rintro ⟨l,hl⟩
    exact (R.first_gt_left.trans_le (R.strictMono_node.monotone (show (⟨0,by omega⟩ : Fin k) ≤ l from Nat.zero_le _))).ne' hl
  have hc := heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal S (Fin.cons a R.node) P
    (Fin.cons_injective_of_injective hnot R.strictMono_node.injective) hdeg (fun l => Fin.cases hin hs l)
  exact heatPolynomialModule_eval_mem_submodule_internal S P hc

end SpaceTimeOptimality.Optimality
