module

public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationCompleteInternal

/-! Every interval in an actual finite equal-section forest lies inside one
initial slab. This is the first geometric prerequisite for proving that every
full tiling selected from the forest is itself an equal-section refinement. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- A current forest leaf is either contained in an earlier catalog node or
disjoint from it. In particular, no catalog interval cuts across a leaf. -/
theorem IsTimeForestCatalog.final_leaf_compatible
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) :
    ∀ x ∈ C, ∀ q : Fin F.slabCount,
      F.slab q ⊆ Set.Ioc x.1 x.2 ∨ Disjoint (F.slab q) (Set.Ioc x.1 x.2) := by
  classical
  induction h with
  | initial =>
      intro x hx q
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      by_cases hqi : q = i
      · subst i
        exact Or.inl Set.Subset.rfl
      · exact Or.inr (P₀.slabs_disjoint q i hqi)
  | @step P Q C hprev hstep ih =>
      intro x hx q
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨r, hr, _⟩ := P.actualEqualMSectionSlab_uniqueParent Q k hstep q
        rcases ih x hx r with hsub | hdisj
        · exact Or.inl (hr.trans hsub)
        · refine Or.inr (Set.disjoint_left.mpr ?_)
          intro t htq htx
          exact hdisj.le_bot ⟨hr htq, htx⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        by_cases hqj : q = j
        · subst j
          exact Or.inl Set.Subset.rfl
        · exact Or.inr (Q.slabs_disjoint q j hqj)

/-- Two nodes in the actual equal-section forest are nested or disjoint. -/
theorem IsTimeForestCatalog.nodes_laminar
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) :
    ∀ x ∈ C, ∀ y ∈ C,
      Set.Ioc x.1 x.2 ⊆ Set.Ioc y.1 y.2 ∨
      Set.Ioc y.1 y.2 ⊆ Set.Ioc x.1 x.2 ∨
      Disjoint (Set.Ioc x.1 x.2) (Set.Ioc y.1 y.2) := by
  classical
  induction h with
  | initial =>
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hij : i = j
      · subst j
        exact Or.inl Set.Subset.rfl
      · exact Or.inr (Or.inr (P₀.slabs_disjoint i j hij))
  | @step P Q C hprev hstep ih =>
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hy with hy | hy
        · exact ih x hx y hy
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          rcases (hprev.step hstep).final_leaf_compatible x
              (Finset.mem_union_left _ hx) j with hsub | hdisj
          · exact Or.inr (Or.inl hsub)
          · exact Or.inr (Or.inr hdisj.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rcases Finset.mem_union.mp hy with hy | hy
        · rcases (hprev.step hstep).final_leaf_compatible y
              (Finset.mem_union_left _ hy) i with hsub | hdisj
          · exact Or.inl hsub
          · exact Or.inr (Or.inr hdisj)
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          by_cases hij : i = j
          · subst j
            exact Or.inl Set.Subset.rfl
          · exact Or.inr (Or.inr (Q.slabs_disjoint i j hij))

/-- Each catalog node is physically contained in an initial time slab. The
catalog is the inductively generated one, not an arbitrary superset. -/
theorem IsTimeForestCatalog.node_has_initial_parent
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) :
    ∀ x ∈ C, ∃ i : Fin P₀.slabCount, Set.Ioc x.1 x.2 ⊆ P₀.slab i := by
  classical
  induction h with
  | initial =>
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, Set.Subset.rfl⟩
  | @step P Q C hprev hstep ih =>
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ih x hx
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨r, hr, _⟩ := P.actualEqualMSectionSlab_uniqueParent Q k hstep q
        have hrC : (P.cut r.castSucc, P.cut r.succ) ∈ C :=
          hprev.roots_leaves_subset.2
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        obtain ⟨i, hi⟩ := ih _ hrC
        exact ⟨i, hr.trans hi⟩

/-- Every slab in a full tiling selected from the actual catalog has a unique
containing initial slab. This alone does not assert equal-section reachability. -/
theorem IsTimeForestCatalog.tiling_slab_unique_initial_parent
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) (Q : TimePartition tEnd)
    (hQ : ∀ q : Fin Q.slabCount, (Q.cut q.castSucc, Q.cut q.succ) ∈ C)
    (q : Fin Q.slabCount) :
    ∃! i : Fin P₀.slabCount, Q.slab q ⊆ P₀.slab i := by
  obtain ⟨i, hi⟩ := h.node_has_initial_parent _ (hQ q)
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hne
  obtain ⟨x, hx⟩ := Q.slab_nonempty q
  exact (P₀.slabs_disjoint j i hne).le_bot ⟨hj hx, hi hx⟩

/-- Every interval in a selected full tiling is compatible with every forest
node: it is a descendant, an ancestor, or disjoint from that node. -/
theorem IsTimeForestCatalog.tiling_slab_node_compatible
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) (Q : TimePartition tEnd)
    (hQ : ∀ q : Fin Q.slabCount, (Q.cut q.castSucc, Q.cut q.succ) ∈ C)
    (q : Fin Q.slabCount) (x : ℝ × ℝ) (hx : x ∈ C) :
    Q.slab q ⊆ Set.Ioc x.1 x.2 ∨
    Set.Ioc x.1 x.2 ⊆ Q.slab q ∨
    Disjoint (Q.slab q) (Set.Ioc x.1 x.2) :=
  h.nodes_laminar _ (hQ q) x hx

end SpaceTimeOptimality.Optimality.TimePartition
