module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRestrictLoadToSlab
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialProjectedRepresentativeInternal

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

/-- The actual-slab temporal L² projection of the actual load has exactly
one degree-`≤j` H-valued polynomial representative. -/
theorem heatTemporalProjectLoadOnSlab_existsUnique
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (j : ℕ)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (i : Fin P.slabCount) :
    letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
      unfold SpatialL2
      infer_instance
    ∃! p : HeatTemporalPolynomialLe n Ω j,
      ∀ q : HeatTemporalPolynomialLe n Ω j,
        inner ℝ
          (heatRestrictLoadToSlab n Ω tEnd P f i -
            p.evalLp (P.cut i.castSucc) (P.cut i.succ))
          (q.evalLp (P.cut i.castSucc) (P.cut i.succ)) = 0 := by
  letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  letI : CompleteSpace (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  let a := P.cut i.castSucc
  let b := P.cut i.succ
  have hab : P.cut i.castSucc < P.cut i.succ :=
    P.cut_strictMono i.castSucc_lt_succ
  let g := heatRestrictLoadToSlab n Ω tEnd P f i
  let K := heatTemporalPolynomial_closedSubmodule_internal n Ω j a b hab
  let e := heatTemporalPolynomial_coeffProductEquiv_internal
    (n := n) (Ω := Ω) j
  have hmem (q : HeatTemporalPolynomialLe n Ω j) : q.evalLp a b ∈ K := by
    let c := e q
    have hrepr : heatTemporalPolynomial_fromCoeffProduct_internal j c = q :=
      e.left_inv q
    change ∃ c, (heatTemporalPolynomial_coeffEvalLinear_internal n Ω j a b) c =
      q.evalLp a b
    refine ⟨c, ?_⟩
    change (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b =
      q.evalLp a b
    rw [hrepr]
  have hsurj (w : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b)))
      (hw : w ∈ K) : ∃ q : HeatTemporalPolynomialLe n Ω j, q.evalLp a b = w := by
    change w ∈ (heatTemporalPolynomial_coeffEvalLinear_internal n Ω j a b).range at hw
    obtain ⟨c, hc⟩ := hw
    exact ⟨heatTemporalPolynomial_fromCoeffProduct_internal j c, hc⟩
  obtain ⟨c, hc, _⟩ :=
    heatTemporalPolynomial_projection_rep_existsUnique_internal n Ω j
      (P.cut i.castSucc) (P.cut i.succ) hab
      (heatRestrictLoadToSlab n Ω tEnd P f i)
  let p := heatTemporalPolynomial_fromCoeffProduct_internal j c
  have hp : p.evalLp a b = K.starProjection g := hc
  refine ⟨p, ?_, ?_⟩
  · intro q
    change inner ℝ (g - p.evalLp a b) (q.evalLp a b) = 0
    rw [hp]
    exact K.starProjection_inner_eq_zero g (q.evalLp a b) (hmem q)
  · intro q hq
    have horth : ∀ w ∈ K, inner ℝ (g - q.evalLp a b) w = 0 := by
      intro w hw
      obtain ⟨v, hv⟩ := hsurj w hw
      rw [← hv]
      exact hq v
    have hproj : K.starProjection g = q.evalLp a b :=
      K.eq_starProjection_of_mem_of_inner_eq_zero (hmem q) horth
    exact HeatTemporalPolynomialLe.evalLp_injective_on_positive_slab_internal
      a b hab (hproj.symm.trans hp.symm)

end SpaceTimeOptimality.Optimality.Provider
