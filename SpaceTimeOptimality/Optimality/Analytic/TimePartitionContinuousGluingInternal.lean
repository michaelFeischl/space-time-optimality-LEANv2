module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

public section

open Set

namespace SpaceTimeOptimality.Optimality

private theorem TimePartition.closedSlab_overlap_of_lt
    {tEnd : {t : ℝ // 0 < t}} (T : TimePartition tEnd)
    {i j : Fin T.slabCount} (hij : i < j) {x : ℝ}
    (hi : x ∈ Icc (T.cut i.castSucc) (T.cut i.succ))
    (hj : x ∈ Icc (T.cut j.castSucc) (T.cut j.succ)) :
    i.succ = j.castSucc ∧ x = T.cut i.succ := by
  have hle : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    omega
  have hcutle := T.cut_strictMono.monotone hle
  have hcutge : T.cut j.castSucc ≤ T.cut i.succ := hj.1.trans hi.2
  have hcut : T.cut i.succ = T.cut j.castSucc := le_antisymm hcutle hcutge
  have hidx : i.succ = j.castSucc := T.cut_strictMono.injective hcut
  exact ⟨hidx, le_antisymm hi.2 (hcut.symm ▸ hj.1)⟩

/-- Continuous functions on the actual closed slabs glue uniquely when their
values agree at each common physical time cut. -/
theorem TimePartition.existsUnique_continuousMap_of_closedSlab_agree
    {tEnd : {t : ℝ // 0 < t}} (T : TimePartition tEnd)
    {E : Type*} [TopologicalSpace E]
    (f : ∀ i : Fin T.slabCount,
      ContinuousMap (Icc (T.cut i.castSucc) (T.cut i.succ)) E)
    (hmatch : ∀ i j : Fin T.slabCount, i.succ = j.castSucc →
      ∀ (hi : T.cut i.succ ∈ Icc (T.cut i.castSucc) (T.cut i.succ))
        (hj : T.cut j.castSucc ∈ Icc (T.cut j.castSucc) (T.cut j.succ)),
        f i ⟨T.cut i.succ, hi⟩ = f j ⟨T.cut j.castSucc, hj⟩) :
    ∃! F : ContinuousMap (Icc (0 : ℝ) tEnd.val) E,
      ∀ i : Fin T.slabCount, ∀ t : ℝ,
        ∀ hi : t ∈ Icc (T.cut i.castSucc) (T.cut i.succ),
          ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
            F ⟨t, ht⟩ = f i ⟨t, hi⟩ := by
  classical
  let X := Icc (0 : ℝ) tEnd.val
  let C : Fin T.slabCount → Set X :=
    fun i => {x | x.val ∈ Icc (T.cut i.castSucc) (T.cut i.succ)}
  have hcover (x : X) : ∃ i, x ∈ C i := by
    by_cases hx0 : x.val = 0
    · let i : Fin T.slabCount := ⟨0, T.slabCount_pos⟩
      refine ⟨i, ?_⟩
      change x.val ∈ Icc (T.cut i.castSucc) (T.cut i.succ)
      rw [hx0]
      have hleft : T.cut i.castSucc = 0 := T.cut_zero
      exact ⟨hleft.le, hleft.symm ▸ (T.cut_strictMono i.castSucc_lt_succ).le⟩
    · have hxpos : 0 < x.val := by
        have hx := x.property.1
        exact lt_of_le_of_ne hx (Ne.symm hx0)
      have hxIoc : x.val ∈ Ioc (0 : ℝ) tEnd.val := ⟨hxpos, x.property.2⟩
      have hxunion : x.val ∈ ⋃ i : Fin T.slabCount, T.slab i := by
        rw [T.iUnion_slab_eq_Ioc]
        exact hxIoc
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxunion
      exact ⟨i, ⟨hi.1.le, hi.2⟩⟩
  have hcompat_lt (i j : Fin T.slabCount) (hij : i < j) (x : ℝ)
      (hi : x ∈ Icc (T.cut i.castSucc) (T.cut i.succ))
      (hj : x ∈ Icc (T.cut j.castSucc) (T.cut j.succ)) :
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := by
    obtain ⟨hidx, hx⟩ := T.closedSlab_overlap_of_lt hij hi hj
    have hi' : T.cut i.succ ∈ Icc (T.cut i.castSucc) (T.cut i.succ) :=
      ⟨(T.cut_strictMono i.castSucc_lt_succ).le, le_rfl⟩
    have hj' : T.cut j.castSucc ∈ Icc (T.cut j.castSucc) (T.cut j.succ) :=
      ⟨le_rfl, (T.cut_strictMono j.castSucc_lt_succ).le⟩
    have hxi : (⟨x, hi⟩ : Icc (T.cut i.castSucc) (T.cut i.succ)) =
        ⟨T.cut i.succ, hi'⟩ := Subtype.ext hx
    have hxj : (⟨x, hj⟩ : Icc (T.cut j.castSucc) (T.cut j.succ)) =
        ⟨T.cut j.castSucc, hj'⟩ :=
      Subtype.ext (hx.trans (congrArg T.cut hidx))
    rw [hxi, hxj]
    exact hmatch i j hidx hi' hj'
  have hcompat (i j : Fin T.slabCount) (x : ℝ)
      (hi : x ∈ Icc (T.cut i.castSucc) (T.cut i.succ))
      (hj : x ∈ Icc (T.cut j.castSucc) (T.cut j.succ)) :
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hcompat_lt i j hij x hi hj
    · subst j
      rfl
    · exact (hcompat_lt j i hij x hj hi).symm
  let pick : X → Fin T.slabCount := fun x => Classical.choose (hcover x)
  have hpick (x : X) : x ∈ C (pick x) := Classical.choose_spec (hcover x)
  let F : X → E := fun x => f (pick x) ⟨x.val, hpick x⟩
  have hF (i : Fin T.slabCount) (x : X) (hx : x ∈ C i) :
      F x = f i ⟨x.val, hx⟩ :=
    hcompat (pick x) i x.val (hpick x) hx
  have hclosed (i : Fin T.slabCount) : IsClosed (C i) := by
    exact isClosed_Icc.preimage continuous_subtype_val
  have hcont (i : Fin T.slabCount) : ContinuousOn F (C i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun x : C i =>
        (⟨x.val.val, x.property⟩ : Icc (T.cut i.castSucc) (T.cut i.succ))) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have hlocal : Continuous (fun x : C i => f i
        (⟨x.val.val, x.property⟩ : Icc (T.cut i.castSucc) (T.cut i.succ))) :=
      (f i).continuous.comp hmap
    convert hlocal using 1
    funext x
    exact hF i x.val x.property
  have hcoverSet : (⋃ i, C i) = (Set.univ : Set X) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hcover x
  have hFcont : Continuous F :=
    (locallyFinite_of_finite C).continuous hcoverSet hclosed hcont
  let F' : ContinuousMap X E := ⟨F, hFcont⟩
  refine ⟨F', ?_, ?_⟩
  · intro i t hi ht
    exact hF i ⟨t, ht⟩ hi
  · intro G hG
    ext x
    obtain ⟨i, hi⟩ := hcover x
    calc
      G x = f i ⟨x.val, hi⟩ := hG i x.val hi x.property
      _ = F' x := (hF i x hi).symm

end SpaceTimeOptimality.Optimality
