module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointGlobalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRestrictLoadToSlabPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauAdjointActualTestEquivInternal

/-! The true polynomial adjoint of a global physical test is independent of
the datum and transfers the original solver load to the continuous load. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The same global bounded polynomial test gives the true load pairing for
every H-valued forcing. Its slab representatives are the unbroken R⋆ tests. -/
theorem TimePartition.radauPolynomialAdjoint_modelLoad_global_internal {T : {t : ℝ // 0<t}}
    (P : TimePartition T) (j : ℕ) (n : {d : ℕ // 0<d})
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (ψ : Fin P.slabCount → PolynomialModule ℝ (SpatialH10 n Ω))
    (hψ : ∀ i m, j+1<m → (ψ i).coeff m=0)
    (hu : ∀ i, ⇑u =ᵐ[volume.restrict (P.slab i)] fun t => PolynomialModule.eval t (ψ i)) :
    ∃ v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)),
      (∀ i, ⇑v =ᵐ[volume.restrict (P.slab i)] ⇑(P.radauPolynomialAdjointInternal i j (ψ i))) ∧
      ‖v‖ ≤ heatRadauAdjointOperatorBoundInternal j*‖u‖ ∧
      ∀ f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)),
        let F i := (heatTemporalProjectLoadOnSlab n Ω T P (j+2) f i).val
        let G i := (P.radauInterpolantPolynomialInternal i j (F i)).val
        (∑ i, ∫ t in P.cut i.castSucc..P.cut i.succ, inner ℝ (PolynomialModule.eval t (G i)) (PolynomialModule.eval t (ψ i)).value.val) =
          inner ℝ f ((spatialH10ValueContinuousInternal n Ω).compLp v) := by
  let : InnerProductSpace ℝ (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  let : CompleteSpace (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  obtain ⟨v,⟨hv,hn⟩,_⟩ := P.radauPolynomialAdjoint_global_internal j u ψ hψ hu
  refine ⟨v,hv,hn,?_⟩
  intro f F G
  let K := spatialH10ValueContinuousInternal n Ω
  let A i := P.radauPolynomialAdjointInternal i j (ψ i)
  have hK (i) : ⇑(K.compLp v) =ᵐ[volume.restrict (P.slab i)] fun t => K ((A i) t) :=
    Filter.EventuallyEq.trans (ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (K.coeFn_compLp v))
      ((hv i).fun_comp K)
  rw [← P.sum_slab_inner_of_ae_internal f (K.compLp v) (fun _ => f) _ (fun _ => Filter.EventuallyEq.rfl) hK]
  apply Finset.sum_congr rfl
  intro i _
  apply (P.radauPolynomialAdjoint_modelLoad_internal i j n Ω f (ψ i) (hψ i)).trans
  rw [L2.inner_def,intervalIntegral.integral_of_le (P.cut_strictMono i.castSucc_lt_succ).le,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [heatRestrictLoadToSlab_ae n Ω T P f i,K.coeFn_compLp (A i)] with t ht hs
  change inner ℝ ((heatRestrictLoadToSlab n Ω T P f i) t) (K.compLp (A i) t) = inner ℝ (f t) (K ((A i) t))
  rw [ht,hs]

/-- Specialization to the actual one-dimensional Radau test, including its
reduced outgoing FE stage. The global test is chosen before all model loads. -/
theorem oneDimRadauPolynomialAdjoint_model_internal {domain : SpatialInterval}
    {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}} (Q : OneDimSpaceTimeMesh domain roots T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (u : OneDimRadauTestRHS domain roots T Q p k) :
    let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
    let Ω := domain.openDomain
    let ψ i := ((oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k u) i).val
    ∃ v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)),
      (∀ i, ⇑v =ᵐ[volume.restrict (Q.time.slab i)] ⇑(Q.time.radauPolynomialAdjointInternal i (k.val-2) (ψ i))) ∧
      ‖v‖ ≤ heatRadauAdjointOperatorBoundInternal (k.val-2)*‖u.val‖ ∧
      ∀ f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)),
        let F i := (heatTemporalProjectLoadOnSlab n Ω T Q.time k.val f i).val
        let G i := (Q.time.radauInterpolantPolynomialInternal i (k.val-2) (F i)).val
        (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ (PolynomialModule.eval t (G i)) (PolynomialModule.eval t (ψ i)).value.val) =
          inner ℝ f ((spatialH10ValueContinuousInternal n Ω).compLp v) := by
  intro n Ω ψ
  have h := Q.time.radauPolynomialAdjoint_modelLoad_global_internal (k.val-2) n Ω u.val ψ
    (fun i => ((oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k u) i).property.1)
    (fun i => (oneDimRadauAdjoint_ordinaryPolynomial_unique_internal Q p k u i).choose_spec.1)
  rcases k with ⟨_ | _ | k,hk⟩
  · omega
  · omega
  · exact h

end SpaceTimeOptimality.Optimality
