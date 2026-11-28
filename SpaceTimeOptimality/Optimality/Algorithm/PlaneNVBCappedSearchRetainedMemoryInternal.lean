module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetainedMemory
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetainedIntervals

/-! Ordinary all-input access laws for actual retained catalog memories. These
lemmas expose stored stages; no search-success or path estimate is assumed. -/

public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchCatalogState
variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {catalog : Finset (ℝ × ℝ)}

theorem retainedMemoryOption_eq_some_iff_internal (state : PlaneNVBCappedSearchCatalogState a catalog)
    (node : {x : ℝ × ℝ // x ∈ catalog}) (memory : PlaneNVBCappedSearchMemory a) :
    state.retainedMemoryOption node = some memory ↔ state.stages node = .retained memory := by
  cases h : state.stages node <;> simp [retainedMemoryOption, h]

theorem mem_retainedIntervals_iff_internal (state : PlaneNVBCappedSearchCatalogState a catalog)
    (node : {x : ℝ × ℝ // x ∈ catalog}) :
    node.val ∈ state.retainedIntervalsInternal ↔
      ∃ memory, state.retainedMemoryOption node = some memory := by
  classical
  simp only [retainedIntervalsInternal, Finset.mem_map, Finset.mem_filter,
    Finset.mem_attach, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨⟨x,hx⟩,⟨memory,hm⟩,heq⟩
    have hn : (⟨x,hx⟩ : {x : ℝ × ℝ // x ∈ catalog}) = node := Subtype.ext heq
    rw [hn] at hm
    exact ⟨memory,(retainedMemoryOption_eq_some_iff_internal state node memory).mpr hm⟩
  · rintro ⟨memory,hm⟩
    exact ⟨node,⟨memory,(retainedMemoryOption_eq_some_iff_internal state node memory).mp hm⟩,rfl⟩

theorem retainedMemoryOption_eq_none_iff_internal (state : PlaneNVBCappedSearchCatalogState a catalog)
    (node : {x : ℝ × ℝ // x ∈ catalog}) :
    state.retainedMemoryOption node = none ↔
      ∀ memory, state.stages node ≠ .retained memory := by
  cases h : state.stages node <;> simp [retainedMemoryOption, h]


/-- Every retained endpoint is an index in the supplied catalog. -/
theorem retainedIntervals_subset_catalog_internal
    (state : PlaneNVBCappedSearchCatalogState a catalog) :
    state.retainedIntervalsInternal ⊆ catalog := by
  classical
  intro x hx
  obtain ⟨node, _, hnode⟩ := Finset.mem_map.mp hx
  exact hnode ▸ node.property

/-- Membership supplies the exact proof needed to read the Option with get. -/
theorem retainedMemoryOption_isSome_of_mem_internal
    (state : PlaneNVBCappedSearchCatalogState a catalog)
    (node : {x : ℝ × ℝ // x ∈ catalog})
    (retained : node.val ∈ state.retainedIntervalsInternal) :
    (state.retainedMemoryOption node).isSome = true := by
  obtain ⟨memory, hmemory⟩ := (mem_retainedIntervals_iff_internal state node).mp retained
  exact congrArg Option.isSome hmemory

end SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchCatalogState
