module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingsInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetainedMemoryInternal
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Lattice

/-! Minimum prices on actual retained tilings. A score is defined only on its
physical path carrier, so no extension to infeasible partitions is required. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- A finite price on actual retained tilings has the source empty/infinite
alternative or an attained finite minimum. Every minimizer is retained. -/
theorem retainedTilingDependentScore_minimum_internal {T : {t : ℝ // 0 < t}}
    (catalog : Finset (ℝ × ℝ)) (Cgrad : {c : ℝ // 1 ≤ c})
    (score : retainedTilings (tEnd := T) catalog Cgrad → NNReal) :
    let paths := retainedTilings (tEnd := T) catalog Cgrad
    let best := ⨅ P : paths, (score P : ENNReal)
    (paths = ∅ ∧ best = ⊤) ∨
      ∃ P : paths, best = (score P : ENNReal) ∧ ∀ Q : paths, score P ≤ score Q := by
  classical
  intro paths best
  by_cases h : paths.Nonempty
  · let : Finite paths := (retainedTilings_finite catalog Cgrad).to_subtype
    let : Nonempty paths := ⟨⟨h.choose, h.choose_spec⟩⟩
    obtain ⟨P, hmin⟩ := Finite.exists_min score
    refine Or.inr ⟨P, le_antisymm (iInf_le _ P) ?_, hmin⟩
    exact le_iInf fun Q => ENNReal.coe_le_coe.mpr (hmin Q)
  · have he : paths = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    let : IsEmpty paths := ⟨fun P => h ⟨P.val, P.property⟩⟩
    exact Or.inl ⟨he, iInf_of_empty _⟩

/-- The extended infimum identifies all minimizing paths, including ties. -/
theorem retainedTilingDependentScore_eq_iInf_iff_internal {T : {t : ℝ // 0 < t}}
    (catalog : Finset (ℝ × ℝ)) (Cgrad : {c : ℝ // 1 ≤ c})
    (score : retainedTilings (tEnd := T) catalog Cgrad → NNReal)
    (P : retainedTilings (tEnd := T) catalog Cgrad) :
    (score P : ENNReal) = ⨅ Q, (score Q : ENNReal) ↔
      ∀ Q, score P ≤ score Q := by
  constructor
  · intro heq Q
    exact ENNReal.coe_le_coe.mp (heq ▸ iInf_le (fun Q => (score Q : ENNReal)) Q)
  · intro hmin
    exact le_antisymm (le_iInf fun Q => ENNReal.coe_le_coe.mpr (hmin Q)) (iInf_le _ P)


/-- An actual retained tiling reads exactly one family of the stored memories.
The path's own retained-membership proofs supply all catalog and get indices. -/
theorem existsUnique_memories_of_retainedTiling_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {catalog : Finset (ℝ × ℝ)} {T : {t : ℝ // 0 < t}}
    (state : PlaneNVBCappedSearchCatalogState a catalog) (Cgrad : {c : ℝ // 1 ≤ c})
    (P : retainedTilings (tEnd := T) state.retainedIntervalsInternal Cgrad) :
    ∃! memories : Fin P.val.slabCount → PlaneNVBCappedSearchMemory a,
      ∀ i, state.stages
        ⟨(P.val.cut i.castSucc, P.val.cut i.succ),
          state.retainedIntervals_subset_catalog_internal (P.property.2 i)⟩ =
        .retained (memories i) := by
  let node (i : Fin P.val.slabCount) : {x : ℝ × ℝ // x ∈ catalog} :=
    ⟨(P.val.cut i.castSucc, P.val.cut i.succ),
      state.retainedIntervals_subset_catalog_internal (P.property.2 i)⟩
  let stored (i : Fin P.val.slabCount) : PlaneNVBCappedSearchMemory a :=
    (state.retainedMemoryOption (node i)).get
      (state.retainedMemoryOption_isSome_of_mem_internal (node i) (P.property.2 i))
  have hstored (i : Fin P.val.slabCount) : state.stages (node i) = .retained (stored i) := by
    apply (state.retainedMemoryOption_eq_some_iff_internal _ _).mp
    exact (Option.some_get _).symm
  refine ⟨stored, hstored, ?_⟩
  intro other hother
  funext i
  have heq := (hother i).symm.trans (hstored i)
  injection heq

end SpaceTimeOptimality.Optimality.TimePartition
