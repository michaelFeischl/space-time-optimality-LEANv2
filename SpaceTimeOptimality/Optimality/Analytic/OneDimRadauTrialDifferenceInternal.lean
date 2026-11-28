module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal

/-! Subtract genuine trial functions on a common fine mesh, preserving both
their continuous representatives and all their physical time polynomials. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})

/-- The difference of the two actual global trial classes has the pointwise
difference representative and the differences of their uniquely selected slab polynomials. -/
theorem oneDimRadauTrial_difference_internal (v u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let rep := oneDimRadauTrialContinuousRepresentative domain roots tEnd Q p k
    let P := fun w i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k w i).choose
    ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k,
      e.val.val = v.val.val - u.val.val ∧ rep e = rep v - rep u ∧ ∀ i, P e i = P v i - P u i := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro rep P
  let h := fun w i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k w i).choose_spec.1
  let D := fun i => P v i - P u i
  have hdeg (i) (m : ℕ) (hm : k.val < m) : (D i).coeff m = 0 := by
    change (P v i).coeff m - (P u i).coeff m = 0
    rw [(h v i).1 m hm,(h u i).1 m hm,sub_self]
  have hfe (i) (t) (ht : t ∈ Q.time.slab i) : PolynomialModule.eval t (D i) ∈ oneDimConformingFESpace domain roots p (Q.spatial i) := by
    rw [show PolynomialModule.eval t (D i) = _ - _ from map_sub _ _ _]
    have hv := (h v i).2.1 t ht
    have hu := (h u i).2.1 t ht
    have mem (x : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) :
        x ∈ oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i) ↔
          x ∈ oneDimConformingFESpace domain roots p (Q.spatial i) :=
      Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) x
    exact (mem _).mp ((oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)).sub_mem ((mem _).mpr hv) ((mem _).mpr hu))
  have heval (i) (t) (ht : t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ)) (ht' : t ∈ Icc (0:ℝ) tEnd.val) :
      (rep v - rep u) ⟨t,ht'⟩ = PolynomialModule.eval t (D i) := by
    change rep v ⟨t,ht'⟩ - rep u ⟨t,ht'⟩ = PolynomialModule.eval t (P v i - P u i)
    rw [map_sub,(h v i).2.2 t ht ht',(h u i).2.2 t ht ht']
  obtain ⟨e,he⟩ := oneDimRadauTrial_exists_of_continuous_slab_polynomials domain roots tEnd Q p k
    (rep v - rep u) D hdeg hfe (fun i t ht => heval i t ⟨ht.1.le,ht.2⟩)
  change rep e = rep v - rep u at he
  have hrep (w) := (oneDimRadauTrialContinuousRepresentative_iff domain roots tEnd Q p k w (rep w)).mp rfl
  refine ⟨e,?_,he,?_⟩
  · apply Lp.ext
    filter_upwards [hrep e,hrep v,hrep u,Lp.coeFn_sub v.val.val u.val.val,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := tEnd.val))]
      with t hE hV hU hs ht
    have ht' : t ∈ Icc (0:ℝ) tEnd.val := ⟨ht.1.le,ht.2.le⟩
    calc
      _ = rep e ⟨t,ht'⟩ := (hE ht').symm
      _ = rep v ⟨t,ht'⟩ - rep u ⟨t,ht'⟩ := congrArg (fun z => z ⟨t,ht'⟩) he
      _ = _ := by rw [hV ht',hU ht',hs,Pi.sub_apply]
  · intro i
    symm
    apply (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k e i).choose_spec.2
    refine ⟨hdeg i,hfe i,?_⟩
    intro t ht ht'
    change rep e ⟨t,ht'⟩ = _
    rw [he]
    exact heval i t ht ht'

end SpaceTimeOptimality.Optimality
