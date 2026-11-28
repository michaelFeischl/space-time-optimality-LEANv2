module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalNestedRefinementGeometryInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseStep
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalEstimatorIdentificationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedNestedReductionWindowInternal

/-! A positive physical phase cannot continue nesting indefinitely under the cited reduction estimates. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBPhysicalPhase_no_infinite_nested_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (j : ℕ) (p : {q : ℕ // 1≤q})
    (Cstb : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (spatial : PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a j p Cr)
    (augmented : PlaneNVBCitedUniformAugmentedInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩ Cstb Cg Cr)
    (reliability : PlaneNVBCitedUniformReliabilityInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩)
    (quasiBest : PlaneNVBCitedUniformQuasiBestInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩ Cstb Cg Cr)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ lam : {q : ℝ // 0<q ∧ q<1})
    {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (gStar : ℕ)
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∀ (A : P.ComparisonMeshInternal k Cg Cr),
      0<A.val.physicalMeasuredEstimator P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr A) p x
        (PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k A.property.1 p hx) f hf →
      (∀ Q : P.ComparisonMeshInternal k Cg Cr,
        Relation.ReflTransGen (fun V W =>
          IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A (.inl V) (.inl W)) A Q →
        Q.val.UsesMassProjectorStabilityInternal p Cstb) →
      ∀ M : ℕ → P.ComparisonMeshInternal k Cg Cr, M 0=A →
        ¬ ∀ n,IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
          (.inl (M n)) (.inl (M (n+1))) := by
  classical
  intro k A hA hprojectors M hzero chain
  let hxQ (Q : P.ComparisonMeshInternal k Cg Cr) :=
    PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
  let hI (Q : P.ComparisonMeshInternal k Cg Cr) :=
    planeNVBComparison_timeRefinement_internal P k Cg Cr Q
  let η (Q : P.ComparisonMeshInternal k Cg Cr) :=
    Q.val.measuredEstimatorInternal P.time j (hI Q) p x (hxQ Q) f hf
  let ηphys (Q : P.ComparisonMeshInternal k Cg Cr) :=
    Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxQ Q) f hf
  have eqη (Q : P.ComparisonMeshInternal k Cg Cr) : ηphys Q=η Q :=
    Q.val.physicalMeasuredEstimator_eq_measuredEstimator_internal P.time j (hI Q) p x (hxQ Q) f hf
  have pathPrefix (i : ℕ) : Relation.ReflTransGen (fun V W =>
      IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A (.inl V) (.inl W)) A (M i) := by
    induction i with
    | zero => rw [hzero]
    | succ i ih => exact ih.tail (chain i)
  have sites (i : ℕ) := hprojectors (M i) (pathPrefix i)
  have edge (i : ℕ) : lam.val*η A<η (M i) ∧
      ∃ S : Finset (M i).val.BulkTagInternal,
        (M i).val.IsBulkMarkingInternal
          (fun tag => ((M i).val.measuredLocalSqInternal P.time j (hI (M i)) p x (hxQ (M i)) f hf tag).val)
          θ.val S ∧ IsPlaneNVBPhysicalNestedRefinement (M i).val (M (i+1)).val k Cg Cr S := by
    have hi := chain i
    change ∃ hpos : 0<ηphys A, lam.val*ηphys A<ηphys (M i) ∧ ∃ S,
      θ.val*(∑ tag,((M i).val.physicalLocalIndicatorSq P.time j (hI (M i)) p x (hxQ (M i)) f hf tag : ℝ)) ≤
        ∑ tag∈S,((M i).val.physicalLocalIndicatorSq P.time j (hI (M i)) p x (hxQ (M i)) f hf tag : ℝ) ∧
      IsPlaneNVBPhysicalNestedRefinement (M i).val (M (i+1)).val k Cg Cr S at hi
    obtain ⟨_,active,S,bulk,event⟩ := hi
    rw [eqη A,eqη (M i)] at active
    rw [(M i).val.physicalLocalIndicatorSq_eq_measuredLocalSq_internal P.time j (hI (M i)) p x (hxQ (M i)) f hf] at bulk
    exact ⟨active,S,bulk,event⟩
  obtain ⟨γ,hγ⟩ := augmented
  obtain ⟨R,hR⟩ := reliability
  obtain ⟨K,hK⟩ := quasiBest
  have cited : PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a (k.val-2) p Cr := by
    simpa only [k,Nat.add_sub_cancel] using spatial
  obtain ⟨L,hL,window⟩ := planeNVBCitedNestedReduction_window_internal
    (a₀:=a) p k Cg Cr γ R K cited θ lam
  have start : 0<η (M 0) := by
    rw [hzero,←eqη A]
    exact hA
  have stop := window P x hx f hf M
  dsimp only at stop
  have stopped : ∃ (i : ℕ), 1 ≤ i ∧ i ≤ L ∧ η (M i) ≤ lam.val * η (M 0) := by
    apply stop
    · simpa only [k,Nat.add_sub_cancel] using start
    · intro i _ _
      obtain ⟨_,S,bulk,event⟩ := edge i
      obtain ⟨reach,children,_,requests⟩ :=
        (M i).val.physicalNestedRefinement_geometry_internal (M (i+1)).val k Cg Cr S event
      refine ⟨S,?_,reach,children,requests⟩
      simpa only [k,Nat.add_sub_cancel] using bulk
    · intro i _
      exact hγ (M i).val (M i).property.2 (sites i)
    · exact hR Cstb P Cg Cr (M 0) (sites 0) x (hxQ (M 0)) f hf
    · exact hK P (M L) (sites L) x (hxQ (M L)) f
  obtain ⟨i,_,_,hstop⟩ := stopped
  rw [hzero] at hstop
  exact (edge i).1.not_ge hstop

end SpaceTimeOptimality.Optimality
