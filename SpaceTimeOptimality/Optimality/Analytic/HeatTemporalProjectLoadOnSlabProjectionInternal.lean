module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlabCharacterization

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The chosen polynomial's actual-slab L² class equals the canonical
orthogonal projection of the actual restricted global load. -/
theorem heatTemporalProjectLoadOnSlab_evalLp_eq_projection_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (j : ℕ)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (i : Fin P.slabCount) :
    (heatTemporalProjectLoadOnSlab n Ω tEnd P j f i).evalLp
        (P.cut i.castSucc) (P.cut i.succ) =
      heatTemporalPolynomial_orthogonalProjection_internal n Ω j
        (P.cut i.castSucc) (P.cut i.succ)
        (P.cut_strictMono i.castSucc_lt_succ)
        (heatRestrictLoadToSlab n Ω tEnd P f i) := by
  letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  letI : CompleteSpace (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  let a := P.cut i.castSucc
  let b := P.cut i.succ
  let g := heatRestrictLoadToSlab n Ω tEnd P f i
  have hab : a < b := P.cut_strictMono i.castSucc_lt_succ
  let K := heatTemporalPolynomial_closedSubmodule_internal n Ω j a b hab
  let p := heatTemporalProjectLoadOnSlab n Ω tEnd P j f i
  let e := heatTemporalPolynomial_coeffProductEquiv_internal
    (n := n) (Ω := Ω) j
  have hmem : p.evalLp a b ∈ K := by
    let c := e p
    have hrepr : heatTemporalPolynomial_fromCoeffProduct_internal j c = p :=
      e.left_inv p
    change ∃ c, (heatTemporalPolynomial_coeffEvalLinear_internal n Ω j a b) c =
      p.evalLp a b
    refine ⟨c, ?_⟩
    change (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b =
      p.evalLp a b
    rw [hrepr]
  have hchar : ∀ q : HeatTemporalPolynomialLe n Ω j,
      inner ℝ (g - p.evalLp a b) (q.evalLp a b) = 0 := by
    exact (heatTemporalProjectLoadOnSlab_iff n Ω tEnd P j f i p).mpr rfl
  have horth : ∀ w ∈ K, inner ℝ (g - p.evalLp a b) w = 0 := by
    intro w hw
    change w ∈ (heatTemporalPolynomial_coeffEvalLinear_internal n Ω j a b).range at hw
    obtain ⟨c, hc⟩ := hw
    let q := heatTemporalPolynomial_fromCoeffProduct_internal j c
    have hq : q.evalLp a b = w := hc
    rw [← hq]
    exact hchar q
  exact (K.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm

end SpaceTimeOptimality.Optimality
