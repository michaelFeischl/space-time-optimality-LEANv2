module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialInnerQuadratureInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectSubdivisionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatDualRieszInnerInternal

/-! Physical polynomial representatives of the selected Radau interpolation
and exact quadrature of true dual-valued polynomial pairings. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The global-coordinate polynomial of the source interpolant on this slab. -/
noncomputable def TimePartition.radauInterpolantPolynomialInternal (F : PolynomialModule ℝ E) :
    {q : PolynomialModule ℝ E // ∀ m, j+1<m → q.coeff m=0} :=
  (P.rightRadauInterpolation i j E (P.radauDefectInputInternal i F)).property.choose

/-- This polynomial is the actual interpolant on the physical interval and
agrees with the original polynomial at every selected right-Radau node. -/
theorem TimePartition.radauInterpolantPolynomial_characterization_internal (F : PolynomialModule ℝ E) :
    let q := (P.radauInterpolantPolynomialInternal i j F).val
    let R := P.rightRadauInterpolation i j E (P.radauDefectInputInternal i F)
    (∀ t : P.slab i, PolynomialModule.eval t.val q = R.val t) ∧
    ∀ l : Fin (j+2), PolynomialModule.eval (P.rightRadauNode i j l) q =
      PolynomialModule.eval (P.rightRadauNode i j l) F := by
  intro q R
  have h (t : P.slab i) : PolynomialModule.eval t.val q=R.val t := (R.property.choose_spec t).symm
  refine ⟨h,fun l => (h ⟨_,P.rightRadauNode_mem_slab i j l⟩).trans ?_⟩
  exact ((P.rightRadauInterpolation_iff i j E _ R).mp rfl) l

/-- Exact quadrature after sending both coefficient families through the same
spatial linear map, covering both the value and gradient pairings. -/
theorem HeatRightRadauRuleInternal.integral_inner_eval_map_internal
    {Z H : Type*} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {hk : 2≤k} {a b : ℝ} {hab : a<b} (R : HeatRightRadauRuleInternal k hk a b hab)
    (L : Z →ₗ[ℝ] H) (F G : PolynomialModule ℝ Z) (m n : ℕ)
    (hF : ∀ s, m<s → F.coeff s=0) (hG : ∀ s, n<s → G.coeff s=0) (hmn : m+n≤2*k-2) :
    (∫ t in a..b, inner ℝ (L (PolynomialModule.eval t F)) (L (PolynomialModule.eval t G))) =
      ∑ l, R.weight l * inner ℝ (L (PolynomialModule.eval (R.node l) F)) (L (PolynomialModule.eval (R.node l) G)) := by
  let mapP := PolynomialModule.map ℝ L
  have deg (A : PolynomialModule ℝ Z) (j : ℕ) (hA : ∀ s, j<s → A.coeff s=0) (s) (hs : j<s) :
      (mapP A).coeff s=0 := by change L (A.coeff s)=0; rw [hA s hs,map_zero]
  have he (A : PolynomialModule ℝ Z) (t : ℝ) :
      PolynomialModule.eval t (mapP A) = L (PolynomialModule.eval t A) := PolynomialModule.eval_map ℝ L A t
  simpa only [he] using R.integral_inner_eval (mapP F) (mapP G) m n (deg F m hF) (deg G n hG) hmn

/-- Exact physical integration of a real strong-dual polynomial against a
primal Hilbert polynomial as long as their actual degree sum is within the rule. -/
theorem HeatRightRadauRuleInternal.integral_dual_eval_internal
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {k : ℕ} {hk : 2≤k} {a b : ℝ} {hab : a<b} (R : HeatRightRadauRuleInternal k hk a b hab)
    (F : PolynomialModule ℝ (StrongDual ℝ Z)) (G : PolynomialModule ℝ Z) (m n : ℕ)
    (hF : ∀ s, m<s → F.coeff s=0) (hG : ∀ s, n<s → G.coeff s=0) (hmn : m+n≤2*k-2) :
    (∫ t in a..b, PolynomialModule.eval t F (PolynomialModule.eval t G)) =
      ∑ l, R.weight l * PolynomialModule.eval (R.node l) F (PolynomialModule.eval (R.node l) G) := by
  let L : StrongDual ℝ Z →ₗ[ℝ] Z := {
    toFun := (InnerProductSpace.toDual ℝ Z).symm
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := fun r z => by simp }
  let F' := PolynomialModule.map ℝ L F
  have hF' (s) (hs : m<s) : F'.coeff s=0 := by change L (F.coeff s) = 0; rw [hF s hs,map_zero]
  have he (t : ℝ) : inner ℝ (PolynomialModule.eval t F') (PolynomialModule.eval t G) =
      PolynomialModule.eval t F (PolynomialModule.eval t G) :=
    (congrArg (fun z : Z => inner ℝ z (PolynomialModule.eval t G)) (PolynomialModule.eval_map ℝ L F t)).trans
      InnerProductSpace.toDual_symm_apply
  simpa only [he] using R.integral_inner_eval F' G m n hF' hG hmn

end SpaceTimeOptimality.Optimality
