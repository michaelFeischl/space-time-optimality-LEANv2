module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialDifferenceInternal

/-! Scalar multiples and the zero function on the exact interval trial carrier. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

/-- Zero is represented by a genuine continuous FE polynomial trial on every mesh. -/
theorem oneDimRadauTrial_zero_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃ u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k, u.val.val=0 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  obtain ⟨u,hu⟩ := oneDimRadauTrial_exists_of_continuous_slab_polynomials domain roots T Q p k
    0 (fun _ => 0) (fun _ _ _ => rfl) (fun i t _ => by
      rw [map_zero]
      exact (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p (Q.spatial i)) _).mp
        (Submodule.zero_mem _)) (fun i t _ ht => (map_zero (PolynomialModule.eval t)).symm)
  refine ⟨u,Lp.ext ?_⟩
  have hrep := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k u 0).mp hu.symm
  filter_upwards [hrep,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T.val)),Lp.coeFn_zero
    (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo (0:ℝ) T.val))] with t h ht h0
  exact (h (Ioo_subset_Icc_self ht)).symm.trans h0.symm

/-- The global value of the scalar multiple is the scalar multiple in L²(V). -/
theorem oneDimRadauTrial_smul_internal (r : ℝ)
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃ w : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k, w.val.val=r•u.val.val := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
  let P (i) := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
  have hP (i) := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose_spec.1
  obtain ⟨w,hw⟩ := oneDimRadauTrial_exists_of_continuous_slab_polynomials domain roots T Q p k (r•f) (fun i => r•P i)
    (fun i m hm => by change r•(P i).coeff m=0; rw [(hP i).1 m hm,smul_zero])
    (fun i t ht => by
      rw [map_smul]
      have mem := Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p (Q.spatial i))
      exact (mem _).mp ((oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)).smul_mem r
        ((mem _).mpr ((hP i).2.1 t ht))))
    (fun i t ht ht' => by
      rw [map_smul,ContinuousMap.smul_apply]
      exact congrArg (r•·) ((hP i).2.2 t ⟨ht.1.le,ht.2⟩ ht'))
  have hu := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k u f).mp rfl
  have he := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k w (r•f)).mp hw.symm
  refine ⟨w,Lp.ext ?_⟩
  filter_upwards [hu,he,Lp.coeFn_smul r u.val.val,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a:=0) (b:=T.val))] with t hv hw hs ht
  have ht' := Ioo_subset_Icc_self ht
  exact (hw ht').symm.trans ((congrArg (r•·) (hv ht')).trans hs.symm)

end SpaceTimeOptimality.Optimality
