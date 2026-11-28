module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBComparisonForestInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchPatchCapInternal

/-! The actual finite spatial cap H_I and truncation of arbitrary conforming
competitors used in gen:finite-space. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

theorem PlaneNVBMeshV2.exists_finiteSearchCap_internal (I : TimePartition T) (M : Fin I.slabCount → Mesh)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) :
    let G := a.slabFloorInternal gStar Cg Cr ⟨K.slabLength s,K.slabLength_pos s⟩
    ∃ H : Mesh,Ref G H ∧ (∀ i,I.slab i⊆K.slab s → Ref (M i) H) ∧
      (∀ V,Ref G V → (∀ i,I.slab i⊆K.slab s → Ref (M i) V) → Ref H V) ∧
      ∀ S : Mesh,Ref G S →
        ∃ U : Mesh,U=S.commonCoarsening H ∧ Ref G U ∧ Ref U H ∧ U.val.cells.toFinset.card≤S.val.cells.toFinset.card ∧
          planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K s U=
            planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K s S := by
  classical
  intro G
  let A := Finset.univ.filter (fun i : Fin I.slabCount => I.slab i⊆K.slab s)
  obtain ⟨H,gh,cover,least,_⟩ := exists_finiteOverlay_internal A G M
  have h (i) (hi : I.slab i⊆K.slab s) : Ref (M i) H := cover i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  refine ⟨H,gh,h,fun V gv c => least V gv (fun i hi => c i (Finset.mem_filter.mp hi).2),?_⟩
  intro S gs
  exact ⟨S.commonCoarsening H,rfl,finiteSearch_meet_price_internal I M j p x hx f K s G S H gs gh h⟩

/-- All spatial search paths on the true truncated price, beginning at the
paper's uniform floor, have uniformly bounded length on this candidate slab. -/
theorem PlaneNVBMeshV2.exists_finiteSearchLengthBound_internal (I : TimePartition T) (M : Fin I.slabCount → Mesh)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) :
    let G := a.slabFloorInternal gStar Cg Cr ⟨K.slabLength s,K.slabLength_pos s⟩
    ∃ B : ℕ, ∀ (S : ℕ → Mesh) (N : ℕ), S 0 = G →
      (∀ n < N, PositivePricePatchStepInternal (planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s)
        (S n) (S (n+1))) → N ≤ B := by
  intro G
  obtain ⟨H, gh, cover, _, _⟩ := exists_finiteSearchCap_internal I M j p x hx f K s gStar Cg Cr
  refine ⟨H.val.cells.toFinset.card - G.val.cells.toFinset.card, ?_⟩
  intro S N start steps
  have inside : Ref (S 0) H := by rwa [start]
  have bound := positiveSearchSteps_le_cap_internal _ H
    (finiteSearch_positive_internalInCap_internal I M j p x hx f K s H cover) S N inside steps
  rw [start] at bound
  omega

end SpaceTimeOptimality.Optimality
