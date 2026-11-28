module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningScaleInternal
import Mathlib.Tactic

open Set

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- When one m-adic generation is no coarser than another, its unit interval
is contained in or disjoint from the older interval. -/
theorem madic_fine_inside_or_disjoint_internal
    (m d e n t : ℕ) (hm : 0 < m)
    (a L : ℝ) (hL : 0 < L) (hde0 : d ≤ e) :
    Set.Ioc (a + ((t : ℝ) / (m : ℝ) ^ e) * L)
      (a + (((t + 1 : ℕ) : ℝ) / (m : ℝ) ^ e) * L) ⊆
        Set.Ioc (a + ((n : ℝ) / (m : ℝ) ^ d) * L)
          (a + (((n + 1 : ℕ) : ℝ) / (m : ℝ) ^ d) * L) ∨
    Disjoint
      (Set.Ioc (a + ((t : ℝ) / (m : ℝ) ^ e) * L)
        (a + (((t + 1 : ℕ) : ℝ) / (m : ℝ) ^ e) * L))
      (Set.Ioc (a + ((n : ℝ) / (m : ℝ) ^ d) * L)
        (a + (((n + 1 : ℕ) : ℝ) / (m : ℝ) ^ d) * L)) := by
  by_cases hde : d ≤ e
  · let h := m ^ (e-d)
    let s := L / (m : ℝ) ^ e
    have hs : 0 < s := div_pos hL (pow_pos (by exact_mod_cast hm) _)
    have hcoarse :
        Set.Ioc (a + ((n : ℝ) / (m : ℝ) ^ d) * L)
          (a + (((n + 1 : ℕ) : ℝ) / (m : ℝ) ^ d) * L) =
        Set.Ioc (a + ((n*h : ℕ) : ℝ) * s)
          (a + ((n*h+h : ℕ) : ℝ) * s) := by
      have hl := madic_address_scale_internal m d e n hm hde L
      have hr := madic_address_scale_internal m d e (n+1) hm hde L
      have hn : (n+1)*h = n*h+h := by ring
      change Set.Ioc _ _ = Set.Ioc _ _
      rw [hl, hr]
      simp only [s, h, hn]
    have hfine :
        Set.Ioc (a + ((t : ℝ) / (m : ℝ) ^ e) * L)
          (a + (((t + 1 : ℕ) : ℝ) / (m : ℝ) ^ e) * L) =
        Set.Ioc (a + (t : ℝ) * s)
          (a + ((t + 1 : ℕ) : ℝ) * s) := by
      dsimp [s]
      congr 1 <;> ring
    rw [hcoarse, hfine]
    rcases grid_unit_inside_or_disjoint_internal a s hs (n*h) h t with hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr hdisj
  · exact False.elim (hde hde0)

/-- Leaves reached independently from the same initial time partition by
equal sections at the same degree are physically nested or disjoint. -/
theorem independent_equalMSection_leaves_laminar_internal
    {tEnd : {t : ℝ // 0 < t}} (k : {d : ℕ // 2 ≤ d})
    (P₀ Q F : TimePartition tEnd)
    (hQ : P₀.IsEqualMSectionRefinement k Q)
    (hF : P₀.IsEqualMSectionRefinement k F)
    (q : Fin Q.slabCount) (f : Fin F.slabCount) :
    Q.slab q ⊆ F.slab f ∨ F.slab f ⊆ Q.slab q ∨
      Disjoint (Q.slab q) (F.slab f) := by
  obtain ⟨i,d,n,hQi,hQL,hQR⟩ := reachable_slab_madic_address_internal k P₀ Q hQ q
  obtain ⟨j,e,t,hFj,hFL,hFR⟩ := reachable_slab_madic_address_internal k P₀ F hF f
  by_cases hij : i = j
  · subst j
    have hQset : Q.slab q =
        Set.Ioc (P₀.cut i.castSucc +
          ((n : ℝ) / (temporalSubdivisionCount k : ℝ) ^ d) * P₀.slabLength i)
          (P₀.cut i.castSucc +
          (((n + 1 : ℕ) : ℝ) / (temporalSubdivisionCount k : ℝ) ^ d) *
            P₀.slabLength i) := by
      simp only [TimePartition.slab, hQL, hQR]
    have hFset : F.slab f =
        Set.Ioc (P₀.cut i.castSucc +
          ((t : ℝ) / (temporalSubdivisionCount k : ℝ) ^ e) * P₀.slabLength i)
          (P₀.cut i.castSucc +
          (((t + 1 : ℕ) : ℝ) / (temporalSubdivisionCount k : ℝ) ^ e) *
            P₀.slabLength i) := by
      simp only [TimePartition.slab, hFL, hFR]
    rw [hQset, hFset]
    have hm : 0 < temporalSubdivisionCount k := temporalSubdivisionCount_pos k
    have hlen := P₀.slabLength_pos i
    by_cases hde : d ≤ e
    · rcases madic_fine_inside_or_disjoint_internal
          (temporalSubdivisionCount k) d e n t hm
          (P₀.cut i.castSucc) (P₀.slabLength i) hlen hde with hsub | hdisj
      · exact Or.inr (Or.inl hsub)
      · exact Or.inr (Or.inr hdisj.symm)
    · have hed : e ≤ d := by omega
      rcases madic_fine_inside_or_disjoint_internal
          (temporalSubdivisionCount k) e d t n hm
          (P₀.cut i.castSucc) (P₀.slabLength i) hlen hed with hsub | hdisj
      · exact Or.inl hsub
      · exact Or.inr (Or.inr hdisj)
  · exact Or.inr (Or.inr (Set.disjoint_left.mpr (by
      intro x hx hy
      exact (P₀.slabs_disjoint i j hij).le_bot ⟨hQi hx, hFj hy⟩)))

end SpaceTimeOptimality.Optimality.TimePartition
