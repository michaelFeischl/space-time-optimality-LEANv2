module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationCorePolynomialInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.TimePartitionContinuousGluingInternal

/-! A single genuine corrected trial on the physical three-neighbor
overlay, constructed from the continuous temporal approximant. -/

public section

open MeasureTheory Set Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain

/-- The corrected polynomials on all literal closed slabs glue into a
genuine globally continuous Radau trial on the three-neighbor realization.
The initial value is the prescribed resolved datum, and the continuous
representative evaluates to the corrected polynomial also at the right
endpoint of every slab. -/
theorem OneDimSpaceTimeMesh.exists_dirichletCorrectedOverlayTrial_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (x : V)
    (W : Fin M.time.slabCount → PolynomialModule ℝ V)
    (hW : ∀ i n,k.val<n → (W i).coeff n=0)
    (hmatch : ∀ i j : Fin M.time.slabCount,i.succ=j.castSucc →
      PolynomialModule.eval (M.time.cut i.succ) (W i)=PolynomialModule.eval (M.time.cut j.castSucc) (W j))
    (hinit : PolynomialModule.eval 0 (W ⟨0,M.time.slabCount_pos⟩)=x)
    (hfe : x∈oneDimConformingFESpace D roots p (M.spatial ⟨0,M.time.slabCount_pos⟩)) :
    ∃ u : OneDimRadauTrialGlobalLpIntersection D roots T M.neighborOverlayInternal p k,
      let v := oneDimRadauTrialContinuousRepresentative D roots T M.neighborOverlayInternal p k u
      v ⟨0,le_rfl,T.property.le⟩=x ∧
      ∀ (i : Fin M.time.slabCount) (t : ℝ) (_ : t∈Icc (M.time.cut i.castSucc) (M.time.cut i.succ))
        (ht : t∈Icc 0 T.val),v ⟨t,ht⟩=PolynomialModule.eval t (M.dirichletCorrectedPolynomialInternal p i (W i)) := by
  let P i := M.dirichletCorrectedPolynomialInternal p i (W i)
  have hp i := M.dirichletCorrectedPolynomial_spec_internal p k i (W i) (hW i)
  let U := M.neighborOverlayInternal
  let v (i : Fin M.time.slabCount) : ContinuousMap (Icc (M.time.cut i.castSucc) (M.time.cut i.succ)) V :=
    ⟨fun t => PolynomialModule.eval t.val (P i),
      (continuous_iff_continuousAt.mpr fun t => (heatPolynomialModule_hasDerivAt_eval_internal (P i) t).continuousAt).comp continuous_subtype_val⟩
  have compat i j (h : i.succ=j.castSucc) (h1 h2) :
      v i ⟨M.time.cut i.succ,h1⟩=v j ⟨M.time.cut j.castSucc,h2⟩ := by
    change PolynomialModule.eval (M.time.cut i.succ) (P i)=PolynomialModule.eval (M.time.cut j.castSucc) (P j)
    rw [(hp i).2.2.1,(hp j).2.1]
    dsimp only
    rw [M.dirichletEndpointCore_matching_internal h,hmatch i j h]
  obtain ⟨F,hF,_⟩ := M.time.existsUnique_continuousMap_of_closedSlab_agree v compat
  obtain ⟨u,hu⟩ := oneDimRadauTrial_exists_of_continuous_slab_polynomials D roots T U p k F P
    (fun i => (hp i).1) (fun i t _ => (hp i).2.2.2 t) (fun i t ht hT => hF i t ⟨ht.1.le,ht.2⟩ hT)
  refine ⟨u,?_⟩
  intro G
  have hv (i) (t) (ht : t∈Icc (M.time.cut i.castSucc) (M.time.cut i.succ)) (hT : t∈Icc 0 T.val) :
      G ⟨t,hT⟩=PolynomialModule.eval t (P i) := (congrArg (fun z : ContinuousMap (Icc 0 T.val) V => z ⟨t,hT⟩) hu).trans (hF i t ht hT)
  refine ⟨?_,hv⟩
  let i : Fin M.time.slabCount := ⟨0,M.time.slabCount_pos⟩
  have hz : M.time.cut i.castSucc=0 := M.time.cut_zero
  have hright : 0≤M.time.cut i.succ := hz ▸ (M.time.cut_strictMono i.castSucc_lt_succ).le
  rw [hv i 0 ⟨hz.le,hright⟩,← hz,(hp i).2.1,hz,hinit]
  have hmem := oneDimConformingFESpace_subset_of_refines p (M.dirichletEndpointCore_refinements_internal i false).1 hfe
  have hval : x.value.val∈oneDimConformingFESpaceL2 D roots p (M.dirichletEndpointCoreInternal i false) := ⟨x,hmem,rfl⟩
  exact ((oneDimSpatialH10Projection_iff D roots p _ x x).mp
    ⟨hmem,(oneDimSpatialL2Projection_apply_of_mem D roots p _ x.value.val hval).symm⟩).symm

end SpaceTimeOptimality.Optimality
