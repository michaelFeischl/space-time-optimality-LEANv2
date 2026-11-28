module

public import Mathlib.Topology.Connected.Basic

/-! A connected set meeting finitely many closed cells cannot separate into
two components of their physical intersection graph. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- A finite closed cover induces chains whenever each physical overlap
inside the connected set gives an edge of the prescribed relation. -/
theorem finiteClosedCover_chain_internal
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {C : Set X} (connected : IsPreconnected C) (K : ι → Set X)
    (closed : ∀ i, IsClosed (K i)) (covered : C ⊆ ⋃ i, K i)
    (R : ι → ι → Prop)
    (edge : ∀ i j, (C ∩ (K i ∩ K j)).Nonempty → R i j)
    (i j : ι) (hi : (C ∩ K i).Nonempty) (hj : (C ∩ K j).Nonempty) :
    Relation.ReflTransGen R i j := by
  classical
  by_contra disconnected
  let A : Set X := ⋃ k : {k : ι // Relation.ReflTransGen R i k}, K k.val
  let B : Set X := ⋃ k : {k : ι // ¬ Relation.ReflTransGen R i k}, K k.val
  have hA : IsClosed A := isClosed_iUnion_of_finite fun k => closed k.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun k => closed k.val
  have cover : C ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (covered hx)
    by_cases reachable : Relation.ReflTransGen R i k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, reachable⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, reachable⟩, hk⟩)
  have meetsA : (C ∩ A).Nonempty := by
    obtain ⟨x, hxC, hxK⟩ := hi
    exact ⟨x, hxC, mem_iUnion.mpr ⟨⟨i, Relation.ReflTransGen.refl⟩, hxK⟩⟩
  have meetsB : (C ∩ B).Nonempty := by
    obtain ⟨x, hxC, hxK⟩ := hj
    exact ⟨x, hxC, mem_iUnion.mpr ⟨⟨j, disconnected⟩, hxK⟩⟩
  obtain ⟨x, hxC, hxA, hxB⟩ :=
    isPreconnected_closed_iff.mp connected A B hA hB cover meetsA meetsB
  obtain ⟨k, hxk⟩ := mem_iUnion.mp hxA
  obtain ⟨l, hxl⟩ := mem_iUnion.mp hxB
  exact l.property (k.property.tail (edge k.val l.val ⟨x, hxC, hxk, hxl⟩))

end SpaceTimeOptimality.Optimality
