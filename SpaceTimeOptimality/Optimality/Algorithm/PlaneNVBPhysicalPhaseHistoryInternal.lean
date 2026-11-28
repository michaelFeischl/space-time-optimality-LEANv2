module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseStep

/-! The fine mesh, catalog and target of an actual completed phase. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem physical_phase_search_history_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let Mesh := P.ComparisonMeshInternal k Cg Cr
    let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
    let Search := Σ F : Mesh, Σ C : Catalog F, {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
    let hxQ := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
    let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxQ Q) f hf
    ∀ (A : Mesh) (pos : 0<η A),
      let target : {t : NNReal // 0<t} := ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
      let initialBudget : {b : ℕ // 0<b} := ⟨P.prismCount,P.prismCount_pos_internal⟩
      let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
      ∀ (z : Mesh ⊕ (Search ⊕ Mesh)),Relation.ReflTransGen phase (.inl A) z →
      ∀ (F : Mesh) (C : Catalog F) (B : {b : ℕ // 0<b}) (s : PlaneNVBCappedSearchCatalogState a C.val),
        z=.inr (.inl ⟨F,C,B,s⟩) →
        η F≤lam.val*η A ∧
          let step := fun (u v : {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val) =>
            IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x (hxQ F) f hf C gStar Cg Cr target (.inl u) (.inl v)
          Relation.ReflTransGen step (initialBudget,PlaneNVBCappedSearchCatalogState.initial a C.val) (B,s) := by
  intro k Mesh Catalog Search hxQ hI η A pos target initialBudget phase z walk
  induction walk with
  | refl => intro F C B s impossible; cases impossible
  | @tail y z walk event ih =>
    intro F C B s eqZ
    subst z
    obtain ⟨_,ev⟩ := event
    rcases y with old | searchOrDone
    · obtain ⟨small,rfl,size,init⟩ := ev
      have sameB : B=initialBudget := Subtype.ext size
      subst B
      subst s
      exact ⟨small,.refl⟩
    · rcases searchOrDone with ⟨F',C',B',s'⟩ | done
      · obtain ⟨same,step⟩ := ev
        cases same
        obtain ⟨small,history⟩ := ih _ _ B' s' rfl
        exact ⟨small,history.tail step⟩
      · exact False.elim ev

theorem physical_phase_accepted_history_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let Mesh := P.ComparisonMeshInternal k Cg Cr
    let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
    let Search := Σ F : Mesh, Σ C : Catalog F, {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
    let hxQ := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
    let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxQ Q) f hf
    ∀ (A : Mesh) (pos : 0<η A),
      let target : {t : NNReal // 0<t} := ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
      let initialBudget : {b : ℕ // 0<b} := ⟨P.prismCount,P.prismCount_pos_internal⟩
      let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
      ∀ U : Mesh,Relation.ReflTransGen phase (.inl A) (.inr (.inr U)) →
      ∃ (F : Mesh) (C : Catalog F) (B : {b : ℕ // 0<b}) (s : PlaneNVBCappedSearchCatalogState a C.val),
        η F≤lam.val*η A ∧
        let coarse := IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x (hxQ F) f hf C gStar Cg Cr target
        Relation.ReflTransGen (fun u v => coarse (.inl u) (.inl v))
          (initialBudget,PlaneNVBCappedSearchCatalogState.initial a C.val) (B,s) ∧
        coarse (.inl (B,s)) (.inr U.val) := by
  intro k Mesh Catalog Search hxQ hI η A pos target initialBudget phase U walk
  rcases walk.cases_tail with imposible | ⟨previous,reached,event⟩
  · cases imposible
  · obtain ⟨_,ev⟩ := event
    rcases previous with nested | pending
    · exact False.elim ev
    · rcases pending with ⟨F,C,B,s⟩ | finished
      · obtain ⟨small,steps⟩ := physical_phase_search_history_internal P j p Cg Cr gStar θ μ lam x hx f hf
          A pos (.inr (.inl ⟨F,C,B,s⟩)) reached F C B s rfl
        exact ⟨F,C,B,s,small,steps,ev⟩
      · exact False.elim ev

end SpaceTimeOptimality.Optimality
