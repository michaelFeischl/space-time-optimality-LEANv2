module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabInterpolationCharacterization

/-! Right-Radau interpolation commutes with bounded real linear maps on an
actual physical time slab. This concerns interpolation, not temporal `L²`
projection. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Map a degree-bounded vector polynomial coefficientwise. -/
private noncomputable def mapRightRadauPolynomial
    {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (j : ℕ) (L : Z →L[ℝ] W)
    (q : {q : PolynomialModule ℝ Z //
      ∀ m : ℕ, j + 1 < m → q.coeff m = 0}) :
    {q : PolynomialModule ℝ W //
      ∀ m : ℕ, j + 1 < m → q.coeff m = 0} := by
  refine ⟨PolynomialModule.map ℝ L.toLinearMap q.val, ?_⟩
  intro m hm
  have hcoeff :
      (PolynomialModule.map ℝ L.toLinearMap q.val).coeff m =
        L (q.val.coeff m) := by
    rfl
  rw [hcoeff, q.property m hm, map_zero]

/-- Right-Radau interpolation at the actual physical nodes commutes pointwise
with any bounded real linear map. -/
theorem TimePartition.rightRadauInterpolation_map_apply_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (Z W : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Z →L[ℝ] W) (v : ContinuousMap (P.slab s) Z)
    (t : P.slab s) :
    L ((P.rightRadauInterpolation s j Z v).val t) =
      (P.rightRadauInterpolation s j W
        ⟨fun x => L (v x), L.continuous.comp v.continuous⟩).val t := by
  let u := P.rightRadauInterpolation s j Z v
  let w : ContinuousMap (P.slab s) W :=
    ⟨fun x => L (v x), L.continuous.comp v.continuous⟩
  let f : P.rightRadauSlabPolynomial s j W := by
    let g : ContinuousMap (P.slab s) W :=
      ⟨fun x => L (u.val x), L.continuous.comp u.val.continuous⟩
    refine ⟨g, ?_⟩
    obtain ⟨q, hq⟩ := u.property
    refine ⟨mapRightRadauPolynomial j L q, ?_⟩
    intro x
    change L (u.val x) =
      PolynomialModule.eval x.val (PolynomialModule.map ℝ L.toLinearMap q.val)
    rw [hq x]
    simpa using (PolynomialModule.eval_map ℝ L.toLinearMap q.val x.val).symm
  have hnodes : ∀ i : Fin (j + 2),
      u.val ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ =
        v ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ :=
    (P.rightRadauInterpolation_iff s j Z v u).1 rfl
  have hf : f = P.rightRadauInterpolation s j W w :=
    (P.rightRadauInterpolation_iff s j W w f).2 (by
      intro i
      dsimp [f, w]
      exact congrArg L (hnodes i))
  have ht := congrArg (fun a : P.rightRadauSlabPolynomial s j W => a.val t) hf
  simpa only [f, w, u, ContinuousMap.coe_mk] using ht

end SpaceTimeOptimality.Optimality
