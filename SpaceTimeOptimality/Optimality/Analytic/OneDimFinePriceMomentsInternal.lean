module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalTimePricesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationPrimitiveInternal

/-! On the fine partition the actual pricing moment polynomial recovers the
selected trial on each entire closed slab, including shared endpoints. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    {P : TimePartition T} (F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P F.time C)
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain


/-- Exact reproduction by the price's degree-k moment on each true fine slab. -/
theorem oneDimPracticalTimeNode_fineSlab_eval_internal
    (f : Lp (SpatialL2 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₁ Ω T P f) (i : Fin F.time.slabCount) :
    let a := F.time.cut i.castSucc
    let b := F.time.cut i.succ
    let coeff := (oneDimPracticalTimeNodeInternal hC u.val.val f hf (a,b)).1
    ∀ t ∈ Icc a b, ∀ ht : t∈Icc 0 T.val, PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val coeff) =
      oneDimRadauTrialContinuousRepresentative domain roots T F p k u ⟨t,ht⟩ := by
  intro a b coeff
  have hnode : (a,b) ∈ C := hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨h0,hab,hT,idx,ha,hb⟩ := hC.node_endpoint_bounds_internal a b hnode
  let hμ := (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)).trans (heatTimeSlabMeasure_le_global_internal T P idx)
  let uI := ((Lp.memLp u.val.val).mono_measure hμ).toLp u.val.val
  obtain ⟨q,⟨hdeg,_,hq⟩,_⟩ := oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T F p k u i
  let d := fun l : Fin (k.val+1) => q.coeff l.val
  have hd : heatTemporalPolynomial_ofCoeffs k.val d=q := heatLoadPolynomial_ofCoeffs_eq_internal q k.val hdeg
  have he : uI=heatHilbertSlabPolynomialEvalLp_internal k.val a b d := by
    apply Lp.ext
    have hu := (oneDimRadauTrialContinuousRepresentative_iff domain roots T F p k u _).mp rfl
    have hp := (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs k.val d) a b).coeFn_toLp
    filter_upwards [((Lp.memLp u.val.val).mono_measure hμ).coeFn_toLp,hu.filter_mono (ae_mono hμ),
      hp,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=b))] with t hval hrep hpoly ht
    have hg : t∈Icc 0 T.val := ⟨h0.trans ht.1.le,ht.2.le.trans hT⟩
    exact hval.trans ((hrep hg).symm.trans ((hq t ⟨ht.1.le,ht.2.le⟩ hg).trans
      ((congrArg (PolynomialModule.eval t) hd.symm).trans hpoly.symm)))
  have hmoment := (oneDimPracticalTimeNodeInternal_spec hC u.val.val f hf (a,b) hnode idx ha hb).1
  have hcoeff : coeff=d := (heatHilbertSlabPolynomialProjection_existsUnique_internal k.val a b hab uI).unique hmoment
    (by intro z; rw [he,sub_self,inner_zero_left])
  intro t ht hg
  rw [hcoeff,hd]
  exact (hq t ht hg).symm



/-- The computed endpoint price vanishes on the fine trial's own first slab
when the initial datum agrees with its actual continuous trace. -/
theorem oneDimPracticalInitialPrice_fineSlab_zero_internal
    (f : Lp (SpatialL2 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₁ Ω T P f) (x : SpatialH10 n₁ Ω)
    (hx : oneDimRadauTrialContinuousRepresentative domain roots T F p k u ⟨0,le_rfl,T.property.le⟩=x) :
    let i : Fin F.time.slabCount := ⟨0,F.time.slabCount_pos⟩
    oneDimPracticalInitialPriceInternal hC u.val.val f hf x (F.time.cut i.castSucc,F.time.cut i.succ)=0 := by
  intro i
  let b := F.time.cut i.succ
  have ha : F.time.cut i.castSucc=0 := F.time.cut_zero
  have hb : 0<b := ha ▸ F.time.cut_strictMono i.castSucc_lt_succ
  have hnode : (0,b)∈C := ha ▸ hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hev := oneDimPracticalTimeNode_fineSlab_eval_internal F p k hC u f hf i 0
    ⟨ha.le,by exact hb.le⟩ ⟨le_rfl,T.property.le⟩
  rw [ha,hx] at hev
  rw [ha]
  apply NNReal.coe_injective
  rw [oneDimPracticalInitialPriceInternal_eq hC u.val.val f hf x b hnode,hev]
  simp

/-- Both independently chosen moment polynomials recover the same trace
at the common cut, for every adjacent pair of fine slabs. -/
theorem oneDimPracticalInterfacePrice_fineSlab_zero_internal
    (f : Lp (SpatialL2 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₁ Ω T P f) (i j : Fin F.time.slabCount)
    (hij : F.time.successor i=some j) :
    oneDimPracticalInterfacePriceInternal hC u.val.val f hf
      (F.time.cut i.castSucc,F.time.cut i.succ) (F.time.cut j.castSucc,F.time.cut j.succ)=0 := by
  have he : i.succ=j.castSucc := by
    unfold TimePartition.successor at hij
    split at hij
    · cases hij
      rfl
    · contradiction
  let b := F.time.cut i.succ
  have hecut : F.time.cut j.castSucc=b := congrArg F.time.cut he.symm
  have hi := F.time.cut_strictMono i.castSucc_lt_succ
  have hj := F.time.cut_strictMono j.castSucc_lt_succ
  have hg : b∈Icc 0 T.val := oneDimSlab_mem_global_internal F i ⟨b,hi,le_rfl⟩
  have e₁ := oneDimPracticalTimeNode_fineSlab_eval_internal F p k hC u f hf i b ⟨hi.le,le_rfl⟩ hg
  have e₂ := oneDimPracticalTimeNode_fineSlab_eval_internal F p k hC u f hf j b ⟨hecut.le,hecut ▸ hj.le⟩ hg
  have node (q : Fin F.time.slabCount) : (F.time.cut q.castSucc,F.time.cut q.succ)∈C :=
    hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩)
  have hjnode := node j
  rw [hecut] at e₂ hjnode ⊢
  apply NNReal.coe_injective
  rw [oneDimPracticalInterfacePriceInternal_eq hC u.val.val f hf _ b _ (node i) hjnode,e₁,e₂]
  simp

end SpaceTimeOptimality.Optimality
