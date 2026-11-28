module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingSiblingPruningInternal
import SpaceTimeOptimality.Optimality.Temporal.MarkedEqualSectionGradingInternal
import SpaceTimeOptimality.Optimality.Temporal.EqualSectionFromCutSetInternal
import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover

/-! A selected full tiling cannot retain only some children of the final
equal-section split. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- Distinct named children of one equal section are physically disjoint. -/
theorem equalChildSlabs_disjoint_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (k : {d : ℕ // 2 ≤ d}) (split : Fin P.slabCount)
    (i j : Fin (temporalSubdivisionCount k)) (hij : i ≠ j) :
    Disjoint (P.equalChildSlab split k i) (P.equalChildSlab split k j) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  change P.equalChildCut split k i.castSucc < x ∧
    x ≤ P.equalChildCut split k i.succ at hxi
  change P.equalChildCut split k j.castSucc < x ∧
    x ≤ P.equalChildCut split k j.succ at hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hcut : P.equalChildCut split k i.succ ≤
        P.equalChildCut split k j.castSucc :=
      (P.equalChildCut_strictMono split k).monotone
        (Fin.succ_le_castSucc_iff.mpr hlt)
    exact (not_lt_of_ge (hxi.2.trans hcut)) hxj.1
  · have hcut : P.equalChildCut split k j.succ ≤
        P.equalChildCut split k i.castSucc :=
      (P.equalChildCut_strictMono split k).monotone
        (Fin.succ_le_castSucc_iff.mpr hgt)
    exact (not_lt_of_ge (hxj.2.trans hcut)) hxi.1

/-- No cut of a genuine partition lies strictly inside one of its slabs. -/
theorem no_cut_inside_slab_internal
    {tEnd : {t : ℝ // 0 < t}} (Q : TimePartition tEnd)
    (q : Fin Q.slabCount) (r : Fin (Q.slabCount + 1))
    (hleft : Q.cut q.castSucc < Q.cut r)
    (hright : Q.cut r < Q.cut q.succ) : False := by
  have hl := Q.cut_strictMono.lt_iff_lt.mp hleft
  have hr := Q.cut_strictMono.lt_iff_lt.mp hright
  change q.val < r.val at hl
  change r.val < q.val + 1 at hr
  omega

/-- If all named children are literal slabs of a full tiling, each physical
child cut is an actual cut of that tiling. -/
theorem child_cuts_mem_of_all_siblings_internal
    {tEnd : {t : ℝ // 0 < t}} (P Q : TimePartition tEnd)
    (k : {d : ℕ // 2 ≤ d}) (split : Fin P.slabCount)
    (hall : ∀ j : Fin (temporalSubdivisionCount k),
      ∃ q : Fin Q.slabCount, Q.slab q = P.equalChildSlab split k j) :
    Set.range (P.equalChildCut split k) ⊆ Set.range Q.cut := by
  intro x hx
  obtain ⟨r, rfl⟩ := hx
  refine Fin.cases ?_ (fun j => ?_) r
  · let z : Fin (temporalSubdivisionCount k) :=
      ⟨0, temporalSubdivisionCount_pos k⟩
    obtain ⟨q,hq⟩ := hall z
    have he := (Set.Ioc_eq_Ioc_iff
      (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp hq
    have hz : z.castSucc = (0 : Fin (temporalSubdivisionCount k + 1)) := rfl
    exact ⟨q.castSucc, by simpa only [hz] using he.1⟩
  ·
    obtain ⟨q,hq⟩ := hall j
    have he := (Set.Ioc_eq_Ioc_iff
      (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp hq
    exact ⟨q.succ, he.2⟩

/-- A partition cut lying in one of its slabs must be that slab's right cut. -/
theorem cut_eq_slab_right_of_mem_internal
    {tEnd : {t : ℝ // 0 < t}} (Q : TimePartition tEnd)
    (r : Fin (Q.slabCount + 1)) (q : Fin Q.slabCount)
    (h : Q.cut r ∈ Q.slab q) : r = q.succ := by
  have hlo : q.castSucc < r := Q.cut_strictMono.lt_iff_lt.mp h.1
  have hhi : r ≤ q.succ := Q.cut_strictMono.le_iff_le.mp h.2
  apply Fin.ext
  change q.val < r.val at hlo
  change r.val ≤ q.val + 1 at hhi
  change r.val = q.val + 1
  omega

/-- When all children are selected slabs, no additional selected cut occurs
strictly inside the split parent. All its cuts are the named child cuts. -/
theorem cuts_inside_parent_are_child_cuts_internal
    {tEnd : {t : ℝ // 0 < t}} (P Q : TimePartition tEnd)
    (k : {d : ℕ // 2 ≤ d}) (split : Fin P.slabCount)
    (hall : ∀ j : Fin (temporalSubdivisionCount k),
      ∃ q : Fin Q.slabCount, Q.slab q = P.equalChildSlab split k j)
    (r : Fin (Q.slabCount + 1))
    (hlo : P.cut split.castSucc ≤ Q.cut r)
    (hhi : Q.cut r ≤ P.cut split.succ) :
    Q.cut r ∈ Set.range (P.equalChildCut split k) := by
  by_cases heq : Q.cut r = P.cut split.castSucc
  · refine ⟨0, ?_⟩
    calc
      P.equalChildCut split k (0 : Fin (temporalSubdivisionCount k + 1)) =
          P.cut split.castSucc := P.equalChildCut_zero split k
      _ = Q.cut r := heq.symm
  have hinside : Q.cut r ∈ P.slab split :=
    ⟨lt_of_le_of_ne hlo (Ne.symm heq), hhi⟩
  obtain ⟨j,hj⟩ := P.mem_equalChildSlab_of_mem_parent split k hinside
  obtain ⟨q,hq⟩ := hall j
  have hr : r = q.succ := Q.cut_eq_slab_right_of_mem_internal r q (hq.symm ▸ hj)
  have he := (Set.Ioc_eq_Ioc_iff
    (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp hq
  exact ⟨j.succ, by rw [hr]; exact he.2.symm⟩

/-- Two actual cuts with no cut between them bound one literal slab. -/
theorem exists_slab_of_no_cut_between_internal
    {tEnd : {t : ℝ // 0 < t}} (R : TimePartition tEnd)
    (a b : ℝ) (hab : a < b)
    (ha : a ∈ Set.range R.cut) (hb : b ∈ Set.range R.cut)
    (hgap : ∀ r : Fin (R.slabCount + 1), ¬ (a < R.cut r ∧ R.cut r < b)) :
    ∃ i : Fin R.slabCount, R.cut i.castSucc = a ∧ R.cut i.succ = b := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  have hrs : r < s := R.cut_strictMono.lt_iff_lt.mp (hr.symm ▸ hs.symm ▸ hab)
  have hsucc : s.val = r.val + 1 := by
    by_contra hne
    have hgapidx : r.val + 1 < s.val := by omega
    let c : Fin (R.slabCount + 1) := ⟨r.val + 1, by omega⟩
    have hrc : r < c := Fin.lt_def.mpr (by dsimp [c]; omega)
    have hcs : c < s := Fin.lt_def.mpr (by dsimp [c]; omega)
    exact hgap c ⟨hr ▸ R.cut_strictMono hrc, hs ▸ R.cut_strictMono hcs⟩
  let i : Fin R.slabCount := ⟨r.val, by omega⟩
  have hir : i.castSucc = r := Fin.ext (by rfl)
  have his : i.succ = s := Fin.ext (by simpa [i, Fin.val_succ] using hsucc.symm)
  exact ⟨i, by rw [hir]; exact hr, by rw [his]; exact hs⟩

/-- Collapsing a complete physical sibling block gives a genuine partition
whose one equal-section step is exactly the original tiling. -/
theorem exists_collapse_all_siblings_internal
    {tEnd : {t : ℝ // 0 < t}} (P Q : TimePartition tEnd)
    (k : {d : ℕ // 2 ≤ d}) (split : Fin P.slabCount)
    (hall : ∀ j : Fin (temporalSubdivisionCount k),
      ∃ q : Fin Q.slabCount, Q.slab q = P.equalChildSlab split k j) :
    ∃ R : TimePartition tEnd, ∃ r : Fin R.slabCount,
      R.slab r = P.slab split ∧ R.IsEqualMSectionStep Q k ∧
      ∀ x : ℝ, x ∈ Set.range R.cut ↔
        x ∈ Set.range Q.cut ∧ x ∉ Set.Ioo (P.cut split.castSucc) (P.cut split.succ) := by
  classical
  let a := P.cut split.castSucc
  let b := P.cut split.succ
  let D := (Finset.univ.image Q.cut).filter (fun x => x ∉ Set.Ioo a b)
  have hchildQ := child_cuts_mem_of_all_siblings_internal P Q k split hall
  have hQ0 : (0 : ℝ) ∈ Set.range Q.cut := ⟨0, Q.cut_zero⟩
  have hQT : tEnd.val ∈ Set.range Q.cut :=
    ⟨⟨Q.slabCount, Nat.lt_succ_self _⟩, Q.cut_last⟩
  have ha0 : 0 ≤ a := by
    dsimp [a]
    rw [← P.cut_zero]
    exact P.cut_strictMono.monotone (Fin.zero_le _)
  have hbT : b ≤ tEnd.val := by
    dsimp [b]
    rw [← P.cut_last]
    exact P.cut_strictMono.monotone (Fin.le_last _)
  have h0not : (0 : ℝ) ∉ Set.Ioo a b := fun h => (not_lt_of_ge ha0) h.1
  have hTnot : tEnd.val ∉ Set.Ioo a b := fun h => (not_lt_of_ge hbT) h.2
  have hDmem (x : ℝ) : x ∈ D ↔ x ∈ Set.range Q.cut ∧ x ∉ Set.Ioo a b := by
    simp only [D, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_range]
  have hD0 : (0 : ℝ) ∈ D := (hDmem _).2 ⟨hQ0, h0not⟩
  have hDT : tEnd.val ∈ D := (hDmem _).2 ⟨hQT, hTnot⟩
  have hDbound (x : ℝ) (hx : x ∈ D) : x ∈ Set.Icc 0 tEnd.val := by
    obtain ⟨r,hr⟩ := (hDmem x).1 hx |>.1
    rw [← hr]
    constructor
    · rw [← Q.cut_zero]
      exact Q.cut_strictMono.monotone (Fin.zero_le _)
    · rw [← Q.cut_last]
      exact Q.cut_strictMono.monotone (Fin.le_last _)
  obtain ⟨R,hR,_⟩ := existsUnique_of_cutFinset_internal tEnd D hD0 hDT hDbound
  have hRrange (x : ℝ) : x ∈ Set.range R.cut ↔
      x ∈ Set.range Q.cut ∧ x ∉ Set.Ioo a b := by
    have h := congrArg (fun S : Finset ℝ => x ∈ S) hR
    have he : x ∈ Set.range R.cut ↔ x ∈ D := by
      simpa only [List.mem_toFinset, List.mem_ofFn, Set.mem_range] using Iff.of_eq h
    exact he.trans (hDmem x)
  have haQ : a ∈ Set.range Q.cut := by
    have h := hchildQ (show P.equalChildCut split k 0 ∈
      Set.range (P.equalChildCut split k) from ⟨0, rfl⟩)
    have hz : P.equalChildCut split k (0 : Fin (temporalSubdivisionCount k + 1)) = a :=
      P.equalChildCut_zero split k
    exact hz ▸ h
  have hbQ : b ∈ Set.range Q.cut := by
    have h := hchildQ (show P.equalChildCut split k
      ⟨temporalSubdivisionCount k, Nat.lt_succ_self _⟩ ∈
      Set.range (P.equalChildCut split k) from ⟨_, rfl⟩)
    simpa only [b, P.equalChildCut_last split k] using h
  have haR : a ∈ Set.range R.cut := (hRrange a).2 ⟨haQ, by simp⟩
  have hbR : b ∈ Set.range R.cut := (hRrange b).2 ⟨hbQ, by simp⟩
  have hgap (r : Fin (R.slabCount + 1)) : ¬ (a < R.cut r ∧ R.cut r < b) := by
    intro hmid
    exact ((hRrange _).1 ⟨r, rfl⟩).2 hmid
  obtain ⟨r,hra,hrb⟩ := R.exists_slab_of_no_cut_between_internal a b
    (P.cut_strictMono split.castSucc_lt_succ) haR hbR hgap
  have hslab : R.slab r = P.slab split := by
    change Set.Ioc (R.cut r.castSucc) (R.cut r.succ) = Set.Ioc a b
    rw [hra,hrb]
  have hchildCut : R.equalChildCut r k = P.equalChildCut split k := by
    funext j
    change R.cut r.castSucc = P.cut split.castSucc at hra
    change R.cut r.succ = P.cut split.succ at hrb
    simp only [TimePartition.equalChildCut, TimePartition.slabLength, hra,hrb]
  have hRange : Set.range Q.cut = Set.range R.cut ∪ Set.range (R.equalChildCut r k) := by
    ext x
    constructor
    · rintro ⟨q,hq⟩
      by_cases hmid : x ∈ Set.Ioo a b
      · right
        rw [hchildCut]
        rw [← hq]
        exact P.cuts_inside_parent_are_child_cuts_internal Q k split hall q
          (by rw [hq]; exact hmid.1.le) (by rw [hq]; exact hmid.2.le)
      · exact Or.inl ((hRrange x).2 ⟨⟨q,hq⟩,hmid⟩)
    · rintro (hx | hx)
      · exact ((hRrange x).1 hx).1
      · rw [hchildCut] at hx
        exact hchildQ hx
  exact ⟨R,r,hslab,R.isEqualMSectionStep_of_cutRange_internal r k Q hRange,
    hRrange⟩

/-- Away from the collapsed parent, a slab of the collapsed partition is a
literal slab of the original fine tiling. -/
theorem collapsed_slab_outside_parent_eq_old_slab_internal
    {tEnd : {t : ℝ // 0 < t}} (R Q : TimePartition tEnd)
    (a b : ℝ)
    (hcut : ∀ x : ℝ, x ∈ Set.range R.cut ↔
      x ∈ Set.range Q.cut ∧ x ∉ Set.Ioo a b)
    (r : Fin R.slabCount)
    (hdisj : Disjoint (R.slab r) (Set.Ioc a b)) :
    ∃ q : Fin Q.slabCount, R.slab r = Q.slab q := by
  let lo := R.cut r.castSucc
  let hi := R.cut r.succ
  have hloQ : lo ∈ Set.range Q.cut := ((hcut lo).1 ⟨r.castSucc,rfl⟩).1
  have hhiQ : hi ∈ Set.range Q.cut := ((hcut hi).1 ⟨r.succ,rfl⟩).1
  have hgap (s : Fin (Q.slabCount + 1)) : ¬ (lo < Q.cut s ∧ Q.cut s < hi) := by
    rintro ⟨hlo,hhi⟩
    by_cases hparent : Q.cut s ∈ Set.Ioo a b
    · have hrmem : Q.cut s ∈ R.slab r := ⟨hlo,hhi.le⟩
      exact hdisj.le_bot ⟨hrmem,⟨hparent.1,hparent.2.le⟩⟩
    · obtain ⟨t,ht⟩ := (hcut _).2 ⟨⟨s,rfl⟩,hparent⟩
      exact R.no_cut_inside_slab_internal r t (by rw [ht]; exact hlo)
        (by rw [ht]; exact hhi)
  obtain ⟨q,hql,hqh⟩ := Q.exists_slab_of_no_cut_between_internal lo hi
    (R.cut_strictMono r.castSucc_lt_succ) hloQ hhiQ hgap
  refine ⟨q, ?_⟩
  change Set.Ioc lo hi = Set.Ioc (Q.cut q.castSucc) (Q.cut q.succ)
  rw [hql,hqh]

/-- A collapsed selected tiling uses only nodes of the preceding catalog.
The classification argument is the output of the actual final forest step. -/
theorem IsTimeForestCatalog.collapse_all_siblings_old_catalog_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ P F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (hprev : IsTimeForestCatalog k P₀ P C)
    (Q : TimePartition tEnd)
    (hQ : ∀ q : Fin Q.slabCount,
      (Q.cut q.castSucc, Q.cut q.succ) ∈ C ∪ F.slabEndpointPairs)
    (split : Fin P.slabCount)
    (hclass : ∀ f : Fin F.slabCount,
      (∃ child : Fin (temporalSubdivisionCount k),
        F.slab f = P.equalChildSlab split k child) ∨
      (∃ s : Fin P.slabCount, s ≠ split ∧ F.slab f = P.slab s))
    (hall : ∀ j : Fin (temporalSubdivisionCount k),
      ∃ q : Fin Q.slabCount, Q.slab q = P.equalChildSlab split k j) :
    ∃ R : TimePartition tEnd, R.IsEqualMSectionStep Q k ∧
      ∀ r : Fin R.slabCount, (R.cut r.castSucc, R.cut r.succ) ∈ C := by
  classical
  obtain ⟨R,rSplit,hslab,hstep,hcut⟩ :=
    P.exists_collapse_all_siblings_internal Q k split hall
  refine ⟨R,hstep,?_⟩
  intro r
  by_cases hre : r = rSplit
  · subst r
    have he := (Set.Ioc_eq_Ioc_iff
      (Or.inl (R.cut_strictMono rSplit.castSucc_lt_succ))).mp hslab
    rw [he.1,he.2]
    exact hprev.roots_leaves_subset.2
      (Finset.mem_image.mpr ⟨split,Finset.mem_univ _,rfl⟩)
  · have hdisj : Disjoint (R.slab r)
        (Set.Ioc (P.cut split.castSucc) (P.cut split.succ)) := by
      change Disjoint (R.slab r) (P.slab split)
      simpa only [hslab] using R.slabs_disjoint r rSplit hre
    obtain ⟨q,hrq⟩ := R.collapsed_slab_outside_parent_eq_old_slab_internal Q
      (P.cut split.castSucc) (P.cut split.succ) hcut r hdisj
    have he := (Set.Ioc_eq_Ioc_iff
      (Or.inl (R.cut_strictMono r.castSucc_lt_succ))).mp hrq
    rw [he.1,he.2]
    rcases Finset.mem_union.mp (hQ q) with hold | hnew
    · exact hold
    · obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hnew
      have hleft : F.cut f.castSucc = Q.cut q.castSucc := congrArg Prod.fst hf
      have hright : F.cut f.succ = Q.cut q.succ := congrArg Prod.snd hf
      have hqf : Q.slab q = F.slab f := by
        change Set.Ioc (Q.cut q.castSucc) (Q.cut q.succ) =
          Set.Ioc (F.cut f.castSucc) (F.cut f.succ)
        rw [hleft,hright]
      rcases hclass f with ⟨child,hchild⟩ | ⟨s,_,hs⟩
      · exfalso
        obtain ⟨x,hx⟩ := Q.slab_nonempty q
        have hxParent : x ∈ P.slab split :=
          (P.equalChildSlab_subset_parent k split child) ((hqf.trans hchild) ▸ hx)
        exact hdisj.le_bot ⟨hrq.symm ▸ hx, hxParent⟩
      · have he' := (Set.Ioc_eq_Ioc_iff
          (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp (hqf.trans hs)
        rw [he'.1,he'.2]
        exact hprev.roots_leaves_subset.2
          (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)

/-- If a full selected tiling contains one child of the last split, it
contains every sibling. The selected intervals come from the exact old/new
forest catalog; no reachability premise for the tiling is used. -/
theorem IsTimeForestCatalog.selected_child_forces_all_siblings_with_classification
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ P F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (hprev : IsTimeForestCatalog k P₀ P C)
    (hstep : P.IsEqualMSectionStep F k) (Q : TimePartition tEnd)
    (hQ : ∀ q : Fin Q.slabCount,
      (Q.cut q.castSucc, Q.cut q.succ) ∈ C ∪ F.slabEndpointPairs) :
    ∃ split : Fin P.slabCount,
      Set.range F.cut = Set.range P.cut ∪ Set.range (P.equalChildCut split k) ∧
      (∀ f : Fin F.slabCount,
        (∃ child : Fin (temporalSubdivisionCount k),
          F.slab f = P.equalChildSlab split k child) ∨
        (∃ r : Fin P.slabCount, r ≠ split ∧ F.slab f = P.slab r)) ∧
      ∀ q₀ : Fin Q.slabCount, ∀ j₀ : Fin (temporalSubdivisionCount k),
        Q.slab q₀ = P.equalChildSlab split k j₀ →
        ∀ j : Fin (temporalSubdivisionCount k),
          ∃ q : Fin Q.slabCount, Q.slab q = P.equalChildSlab split k j := by
  classical
  obtain ⟨split, hRange, hclass⟩ := P.classify_actualEqualMSectionSlab F k hstep
  have hparent : (P.cut split.castSucc, P.cut split.succ) ∈ C ∪ F.slabEndpointPairs :=
    Finset.mem_union_left _
      (hprev.roots_leaves_subset.2
        (Finset.mem_image.mpr ⟨split, Finset.mem_univ _, rfl⟩))
  have hinside_class (q : Fin Q.slabCount)
      (hmem : (Q.cut q.castSucc, Q.cut q.succ) ∈ C ∪ F.slabEndpointPairs)
      (hinside : Q.slab q ⊆ P.slab split) :
      Q.slab q = P.slab split ∨
        ∃ j : Fin (temporalSubdivisionCount k),
          Q.slab q = P.equalChildSlab split k j := by
    rcases Finset.mem_union.mp hmem with hold | hnew
    · exact Or.inl (hprev.old_node_inside_current_leaf_eq Q q split hold hinside)
    · obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hnew
      have hleft : F.cut f.castSucc = Q.cut q.castSucc := congrArg Prod.fst hf
      have hright : F.cut f.succ = Q.cut q.succ := congrArg Prod.snd hf
      have heq : Q.slab q = F.slab f := by
        change Set.Ioc (Q.cut q.castSucc) (Q.cut q.succ) =
          Set.Ioc (F.cut f.castSucc) (F.cut f.succ)
        rw [hleft, hright]
      rcases hclass f with ⟨child, hchild⟩ | ⟨r, hrne, hunchanged⟩
      · exact Or.inr ⟨child, heq.trans hchild⟩
      · exfalso
        obtain ⟨x, hx⟩ := Q.slab_nonempty q
        have hxr : x ∈ P.slab r := (heq.trans hunchanged) ▸ hx
        exact (P.slabs_disjoint r split hrne).le_bot ⟨hxr, hinside hx⟩
  refine ⟨split, hRange, hclass, ?_⟩
  intro q₀ j₀ hq₀ j
  by_cases hj : j = j₀
  · subst j
    exact ⟨q₀, hq₀⟩
  obtain ⟨f, _, _, hf⟩ := P.exists_actualEqualChildSlab_fixed F k split hRange j
  obtain ⟨x, hxF⟩ := F.slab_nonempty f
  have hxChild : x ∈ P.equalChildSlab split k j := hf ▸ hxF
  have hxParent : x ∈ P.slab split := (P.equalChildSlab_subset_parent k split j) hxChild
  have hxGlobal : x ∈ Set.Ioc 0 tEnd.val := by
    rw [← P.iUnion_slab_eq_Ioc]
    exact Set.mem_iUnion.mpr ⟨split, hxParent⟩
  rw [← Q.iUnion_slab_eq_Ioc] at hxGlobal
  obtain ⟨q, hxQ⟩ := Set.mem_iUnion.mp hxGlobal
  have hnotContain : ¬ P.slab split ⊆ Q.slab q := by
    intro hcontain
    obtain ⟨y, hy⟩ := Q.slab_nonempty q₀
    have hyParent : y ∈ P.slab split :=
      (P.equalChildSlab_subset_parent k split j₀) (hq₀ ▸ hy)
    have hqq₀ : q = q₀ := by
      by_contra hne
      exact (Q.slabs_disjoint q q₀ hne).le_bot ⟨hcontain hyParent, hy⟩
    subst q
    have hxOther : x ∈ P.equalChildSlab split k j₀ := hq₀ ▸ hxQ
    exact (P.equalChildSlabs_disjoint_internal k split j j₀ hj).le_bot
      ⟨hxChild, hxOther⟩
  have hlam := (hprev.step hstep).nodes_laminar _ (hQ q) _ hparent
  change Q.slab q ⊆ P.slab split ∨ P.slab split ⊆ Q.slab q ∨
    Disjoint (Q.slab q) (P.slab split) at hlam
  have hinside : Q.slab q ⊆ P.slab split := by
    rcases hlam with hsub | hsup | hdisj
    · exact hsub
    · exact False.elim (hnotContain hsup)
    · exact False.elim (hdisj.le_bot ⟨hxQ, hxParent⟩)
  rcases hinside_class q (hQ q) hinside with hparentEq | ⟨j', hchildEq⟩
  · exact False.elim (hnotContain (hparentEq ▸ Set.Subset.rfl))
  · have hj' : j' = j := by
      by_contra hne
      have hxOther : x ∈ P.equalChildSlab split k j' := hchildEq ▸ hxQ
      exact (P.equalChildSlabs_disjoint_internal k split j j' (Ne.symm hne)).le_bot
        ⟨hxChild, hxOther⟩
    subst j'
    exact ⟨q, hchildEq⟩

/-- The selected-child consequence without exposing the auxiliary split
classification. -/
theorem IsTimeForestCatalog.selected_child_forces_all_siblings
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ P F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (hprev : IsTimeForestCatalog k P₀ P C)
    (hstep : P.IsEqualMSectionStep F k) (Q : TimePartition tEnd)
    (hQ : ∀ q : Fin Q.slabCount,
      (Q.cut q.castSucc, Q.cut q.succ) ∈ C ∪ F.slabEndpointPairs) :
    ∃ split : Fin P.slabCount,
      ∀ q₀ : Fin Q.slabCount, ∀ j₀ : Fin (temporalSubdivisionCount k),
        Q.slab q₀ = P.equalChildSlab split k j₀ →
        ∀ j : Fin (temporalSubdivisionCount k),
          ∃ q : Fin Q.slabCount, Q.slab q = P.equalChildSlab split k j := by
  obtain ⟨split,_,_,hall⟩ :=
    hprev.selected_child_forces_all_siblings_with_classification hstep Q hQ
  exact ⟨split,hall⟩

/-- A full tiling whose slabs are all whole slabs of another partition is
that partition itself. -/
theorem eq_of_all_slabs_are_slabs_internal
    {tEnd : {t : ℝ // 0 < t}} (P Q : TimePartition tEnd)
    (hQ : ∀ q : Fin Q.slabCount,
      ∃ i : Fin P.slabCount, Q.slab q = P.slab i) : Q = P := by
  classical
  have hP : ∀ i : Fin P.slabCount,
      ∃ q : Fin Q.slabCount, Q.slab q = P.slab i := by
    intro i
    obtain ⟨x,hx⟩ := P.slab_nonempty i
    have hxGlobal : x ∈ Set.Ioc 0 tEnd.val := by
      rw [← P.iUnion_slab_eq_Ioc]
      exact Set.mem_iUnion.mpr ⟨i,hx⟩
    rw [← Q.iUnion_slab_eq_Ioc] at hxGlobal
    obtain ⟨q,hqx⟩ := Set.mem_iUnion.mp hxGlobal
    obtain ⟨j,hqj⟩ := hQ q
    have hij : j = i := by
      by_contra hne
      exact (P.slabs_disjoint j i hne).le_bot ⟨hqj ▸ hqx,hx⟩
    exact ⟨q, by simpa only [hij] using hqj⟩
  have hrange : Set.range Q.cut = Set.range P.cut := by
    ext x
    constructor
    · rintro ⟨r,rfl⟩
      refine Fin.cases ?_ (fun q => ?_) r
      · exact ⟨0, P.cut_zero.trans Q.cut_zero.symm⟩
      · obtain ⟨i,hi⟩ := hQ q
        have he := (Set.Ioc_eq_Ioc_iff
          (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp hi
        exact ⟨i.succ,he.2.symm⟩
    · rintro ⟨r,rfl⟩
      refine Fin.cases ?_ (fun i => ?_) r
      · exact ⟨0, Q.cut_zero.trans P.cut_zero.symm⟩
      · obtain ⟨q,hq⟩ := hP i
        have he := (Set.Ioc_eq_Ioc_iff
          (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp hq
        exact ⟨q.succ,he.2⟩
  have hfin : (List.ofFn Q.cut).toFinset = (List.ofFn P.cut).toFinset := by
    ext x
    simpa only [List.mem_toFinset,List.mem_ofFn,Set.mem_range] using
      (Set.ext_iff.mp hrange x)
  exact cutFinset_injective_internal hfin

/-- Every full tiling selected from the actual finite equal-section forest
catalog is itself reachable from the initial time partition by genuine equal
section steps. The catalog need not be minimal, but it must be generated by
`IsTimeForestCatalog`; the assertion is false for arbitrary supersets. -/
theorem IsTimeForestCatalog.selected_tiling_isEqualMSectionRefinement_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) :
    ∀ Q : TimePartition tEnd,
      (∀ q : Fin Q.slabCount,
        (Q.cut q.castSucc, Q.cut q.succ) ∈ C) →
      P₀.IsEqualMSectionRefinement k Q := by
  classical
  induction h with
  | initial =>
      intro Q hQ
      have hslabs : ∀ q : Fin Q.slabCount,
          ∃ i : Fin P₀.slabCount, Q.slab q = P₀.slab i := by
        intro q
        obtain ⟨i,_,he⟩ := Finset.mem_image.mp (hQ q)
        refine ⟨i, ?_⟩
        change Set.Ioc (Q.cut q.castSucc) (Q.cut q.succ) =
          Set.Ioc (P₀.cut i.castSucc) (P₀.cut i.succ)
        have hleft : P₀.cut i.castSucc = Q.cut q.castSucc := congrArg Prod.fst he
        have hright : P₀.cut i.succ = Q.cut q.succ := congrArg Prod.snd he
        rw [hleft,hright]
      have hQP : Q = P₀ := eq_of_all_slabs_are_slabs_internal P₀ Q hslabs
      subst Q
      exact Relation.ReflTransGen.refl
  | @step P F C hprev hstep ih =>
      intro Q hQ
      obtain ⟨split,_,hclass,hforce⟩ :=
        hprev.selected_child_forces_all_siblings_with_classification hstep Q hQ
      by_cases hhas : ∃ q : Fin Q.slabCount,
          ∃ j : Fin (temporalSubdivisionCount k),
            Q.slab q = P.equalChildSlab split k j
      · obtain ⟨q₀,j₀,hq₀⟩ := hhas
        have hall := hforce q₀ j₀ hq₀
        obtain ⟨R,hRQ,hR⟩ :=
          hprev.collapse_all_siblings_old_catalog_internal Q hQ split hclass hall
        exact Relation.ReflTransGen.tail (ih R hR) hRQ
      · have hQold : ∀ q : Fin Q.slabCount,
            (Q.cut q.castSucc, Q.cut q.succ) ∈ C := by
          intro q
          rcases Finset.mem_union.mp (hQ q) with hold | hnew
          · exact hold
          · obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hnew
            have hleft : F.cut f.castSucc = Q.cut q.castSucc :=
              congrArg Prod.fst hf
            have hright : F.cut f.succ = Q.cut q.succ :=
              congrArg Prod.snd hf
            have hqf : Q.slab q = F.slab f := by
              change Set.Ioc (Q.cut q.castSucc) (Q.cut q.succ) =
                Set.Ioc (F.cut f.castSucc) (F.cut f.succ)
              rw [hleft,hright]
            rcases hclass f with ⟨j,hchild⟩ | ⟨s,_,hs⟩
            · exact False.elim (hhas ⟨q,j,hqf.trans hchild⟩)
            · have he := (Set.Ioc_eq_Ioc_iff
                (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp (hqf.trans hs)
              rw [he.1,he.2]
              exact hprev.roots_leaves_subset.2
                (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)
        exact ih Q hQold

end SpaceTimeOptimality.Optimality.TimePartition
