module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalQuasiOrthogonalityEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredRegularGraphRecurrenceInternal
public import SpaceTimeOptimality.Optimality.FiniteReductionWindowInternal

/-! A uniform finite stopping bound for every planar nested prefix with
legal measured bulk markings and the actual requested geometric refinements. -/

public section

open Set Filter MeasureTheory TopologicalSpace Topology

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a₀ : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a₀ T

/-- A single finite length reduces every positive nested planar phase,
including any bulk marking and every geometric realization of its requests.
A prefix that reaches the positive stopping threshold early is also covered. Constants precede the
initial mesh, data, sequence, and every marking choice. -/
theorem planeNVBCitedNestedReduction_window_internal
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (γ R K : {c : ℝ // 0<c})
    (cited : PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a₀ (k.val-2) p Cr)
    (θ : {c : ℝ // 0<c ∧ c≤1}) (rate : {c : ℝ // 0<c ∧ c<1}) :
    ∃ L : ℕ, 0<L ∧
    ∀ (P : SpaceTime) (x : V₂)
      (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
      (M : ℕ → P.ComparisonMeshInternal k Cg Cr),
      let hxM i := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k (M i).property.1 p hx
      let hI i := planeNVBComparison_timeRefinement_internal P k Cg Cr (M i)
      let η i := (M i).val.measuredEstimatorInternal P.time (k.val-2) (hI i) p x (hxM i) f hf
      let localSq i := (M i).val.measuredLocalSqInternal P.time (k.val-2) (hI i) p x (hxM i) f hf
      0<η 0 →
      (∀ i<L, rate.val*η 0<η i →
        ∃ S : Finset (M i).val.BulkTagInternal,
          (M i).val.IsBulkMarkingInternal (fun tag => (localSq i tag).val) θ.val S ∧
          Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) (M i).val (M (i+1)).val ∧
          (∀ q∈(M i).val.time.closedTimeMarksInternal k Cg (Finset.univ.filter fun q => Sum.inl q∈S),
            ∀ b : Fin (temporalSubdivisionCount k),∃ v,
              (M (i+1)).val.time.slab v=(M i).val.time.equalChildSlab q k b) ∧
          (∀ v,∃ q,(M (i+1)).val.time.slab v⊆(M i).val.time.slab q ∧
            ∀ z∈(M i).val.markedSpatialRequestsInternal S q,
              PlaneNVBTree.isInternalAt (((M (i+1)).val.spatial v).val.refinement z.root) z.path)) →
      (∀ i≤L,PlaneNVBAugmentedRadauInfSupInternal (M i).val p k γ.val) →
      PlaneNVBCitedReliabilityAtInternal P p k Cg Cr R (M 0) x (hxM 0) f hf →
      PlaneNVBCitedQuasiBestAtInternal P p k Cg Cr K (M L) x (hxM L) f →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ η i ≤ rate.val * η 0 := by
  obtain ⟨a,B,ha,ha',hB,hrec⟩ := planeNVB_measuredRegularGraphRecurrence_internal Ω r a₀ (k.val-2) p Cr
    θ.val θ.property.1 θ.property.2 cited
  obtain ⟨c,_,hlim,hA⟩ := planeNVBPhysicalQuasiOrthogonality_estimator_internal (a:=a₀) p k Cg Cr γ R K
  obtain ⟨N,hwindow⟩ := exists_uniform_finite_reduction_window_of_sublinear a B rate.val
    ha ha' hB.le rate.property.1 c hlim
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  intro P x hx f hf M hxM hI η localSq hstart htrans hstab hrel hbest
  by_cases active : ∀ i<N+1,rate.val*η 0<η i
  · let z i := planeNVBSelectedGraphPointInternal (M i).val.time (M i).val.spatial (k.val-2) p x (hxM i) f
    let D i := ‖z (i+1)-z i‖
    have step (i : ℕ) (hi : i≤N) :
        Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) (M i).val (M (i+1)).val ∧
        η (i+1)^2≤a*η i^2+B*D i^2 := by
      obtain ⟨S,bulk,reach,children,realizes⟩ := htrans i (by omega) (active i (by omega))
      let k' : {q : ℕ // 2≤q} := ⟨k.val-2+2,Nat.le_add_left 2 (k.val-2)⟩
      have hk' : k'=k := Subtype.ext (Nat.sub_add_cancel k.property)
      let Q : (M i).val.ComparisonMeshInternal k' Cg Cr :=
        ⟨(M (i+1)).val,by simpa only [hk'] using reach,(M (i+1)).property.2⟩
      have childTransport (l : {q : ℕ // 2≤q}) (hl : l=k) :
          ∀ q∈(M i).val.time.closedTimeMarksInternal l Cg
            (Finset.univ.filter fun q => Sum.inl q∈S),
            ∀ b : Fin (temporalSubdivisionCount l),∃ v,
              (M (i+1)).val.time.slab v=(M i).val.time.equalChildSlab q l b := by
        subst l
        exact children
      refine ⟨reach,?_⟩
      exact hrec Cg (M i).val (M i).property.2 Q P.time (hI i) x (hxM i) f hf S bulk
        (childTransport k' hk') realizes
    have nest (i j : ℕ) (hij : i≤j) (hj : j≤N+1) :
        Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) (M i).val (M j).val := by
      induction j,hij using Nat.le_induction with
      | base => exact .refl
      | succ j hj' ih => exact (ih (by omega)).trans (step j (by omega)).1
    have block := hA P x hx f hf M 0 N
      (fun i _ j hj hij => nest i j hij (by simpa only [Nat.zero_add] using (Finset.mem_Icc.mp hj).2))
      (fun i hi => hstab i (by simpa only [Nat.zero_add] using (Finset.mem_Icc.mp hi).2))
      hrel (by simpa only [Nat.zero_add] using hbest)
    apply hwindow η D (fun i _ => Real.sqrt_nonneg _) (fun i hi => (step i hi).2)
    simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using block
  · push Not at active
    obtain ⟨i,hi,hstop⟩ := active
    have strict : rate.val*η 0<η 0 := mul_lt_of_lt_one_left hstart rate.property.2
    have hn : i≠0 := fun he => by subst i; exact strict.not_ge hstop
    exact ⟨i,by omega,hi.le,hstop⟩

end SpaceTimeOptimality.Optimality
