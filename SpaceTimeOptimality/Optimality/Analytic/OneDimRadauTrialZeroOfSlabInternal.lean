module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauInitialTraceZeroIffVZeroInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover
import Mathlib.MeasureTheory.Function.LpSpace.Basic

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem slab_representatives_eq_on_Ioo_of_propagation
    {tEnd : {t : ℝ // 0 < t}} (T : TimePartition tEnd)
    {V : Type*} (f g : Icc (0 : ℝ) tEnd.val → V)
    (hinit : f ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩ =
      g ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩)
    (hlocal : ∀ i : Fin T.slabCount,
      (∀ htLeft : T.cut i.castSucc ∈ Icc (0 : ℝ) tEnd.val,
        f ⟨T.cut i.castSucc, htLeft⟩ = g ⟨T.cut i.castSucc, htLeft⟩) →
      ∀ t ∈ Icc (T.cut i.castSucc) (T.cut i.succ),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨t, ht⟩ = g ⟨t, ht⟩) :
    ∀ t ∈ Ioo (0 : ℝ) tEnd.val,
      ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val, f ⟨t, ht⟩ = g ⟨t, ht⟩ := by
  have hcut (j : Fin (T.slabCount + 1)) :
      T.cut j ∈ Icc (0 : ℝ) tEnd.val := by
    constructor
    · rw [← T.cut_zero]
      exact T.cut_strictMono.monotone (Fin.zero_le j)
    · rw [← T.cut_last]
      exact T.cut_strictMono.monotone (Fin.le_last j)
  have hcuts : ∀ j : Fin (T.slabCount + 1),
      f ⟨T.cut j, hcut j⟩ = g ⟨T.cut j, hcut j⟩ := by
    intro j
    induction j using Fin.induction with
    | zero =>
        have hz : (⟨T.cut (0 : Fin (T.slabCount + 1)), hcut 0⟩ :
            Icc (0 : ℝ) tEnd.val) = ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩ :=
          Subtype.ext T.cut_zero
        rw [hz]
        exact hinit
    | succ i hi =>
        have hleft : ∀ htLeft : T.cut i.castSucc ∈ Icc (0 : ℝ) tEnd.val,
            f ⟨T.cut i.castSucc, htLeft⟩ = g ⟨T.cut i.castSucc, htLeft⟩ := by
          intro htLeft
          exact hi
        exact hlocal i hleft (T.cut i.succ)
          ⟨(T.cut_strictMono i.castSucc_lt_succ).le, le_rfl⟩ (hcut i.succ)
  intro t ht htGlobal
  have htIoc : t ∈ Ioc (0 : ℝ) tEnd.val := ⟨ht.1, ht.2.le⟩
  have htCover : t ∈ ⋃ i : Fin T.slabCount, T.slab i := by
    rw [T.iUnion_slab_eq_Ioc]
    exact htIoc
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp htCover
  have htClosed : t ∈ Icc (T.cut i.castSucc) (T.cut i.succ) :=
    ⟨hi.1.le, hi.2⟩
  have hleft : ∀ htLeft : T.cut i.castSucc ∈ Icc (0 : ℝ) tEnd.val,
      f ⟨T.cut i.castSucc, htLeft⟩ = g ⟨T.cut i.castSucc, htLeft⟩ := by
    intro htLeft
    exact hcuts i.castSucc
  exact hlocal i hleft t htClosed htGlobal

/-- Vanishing at the initial cut and propagation of zero over every actual
closed slab force the same global trial L²(V) class to vanish. -/
theorem oneDimRadauTrial_eq_zero_of_slab_zero_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (hzero : oneDimRadauTrialInitialHTrace domain rootCount tEnd Q p k u = 0)
    (hlocal :
      (letI : Fact (Bornology.IsBounded
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
      let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
      ∀ i : Fin Q.time.slabCount,
        (∀ htLeft : Q.time.cut i.castSucc ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨Q.time.cut i.castSucc, htLeft⟩ = 0) →
        ∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
          ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val, f ⟨t, ht⟩ = 0)) :
    u.val.val = 0 := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
  have hinit : f ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩ = 0 :=
    (oneDimRadauTrialInitialHTrace_eq_zero_iff_V_zero_internal
      domain rootCount tEnd Q p k u).mp hzero
  have hlocalEq : ∀ i : Fin Q.time.slabCount,
      (∀ htLeft : Q.time.cut i.castSucc ∈ Icc (0 : ℝ) tEnd.val,
        f ⟨Q.time.cut i.castSucc, htLeft⟩ =
          (0 : Icc (0 : ℝ) tEnd.val →
            SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
            ⟨Q.time.cut i.castSucc, htLeft⟩) →
      ∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨t, ht⟩ =
            (0 : Icc (0 : ℝ) tEnd.val →
              SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) ⟨t, ht⟩ := by
    intro i hleft t ht htGlobal
    have hl : ∀ htLeft : Q.time.cut i.castSucc ∈ Icc (0 : ℝ) tEnd.val,
        f ⟨Q.time.cut i.castSucc, htLeft⟩ = 0 := by
      intro htLeft
      simpa only [Pi.zero_apply] using hleft htLeft
    simpa only [Pi.zero_apply] using hlocal i hl t ht htGlobal
  have hpoint := slab_representatives_eq_on_Ioo_of_propagation Q.time
    f (0 : Icc (0 : ℝ) tEnd.val →
      SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (by simpa only [Pi.zero_apply] using hinit) hlocalEq
  have hrep : ∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
      ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
        f ⟨t, ht⟩ =
          (u.val.val : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t :=
    (oneDimRadauTrialContinuousRepresentative_iff domain rootCount tEnd Q p k u f).mp rfl
  apply Lp.ext
  filter_upwards [hrep, ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_zero (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val))]
      with t hrepT ht hzeroT
  have htGlobal : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ht.1.le, ht.2.le⟩
  have hft : f ⟨t, htGlobal⟩ = 0 := by
    simpa only [Pi.zero_apply] using hpoint t ht htGlobal
  rw [← hrepT htGlobal, hft]
  simpa only [Pi.zero_apply] using hzeroT.symm

/-- Two trials with the same initial H trace are equal when agreement at each
incoming cut propagates across its actual closed slab. -/
theorem oneDimRadauTrial_eq_of_slab_eq_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u v : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (hinitial : oneDimRadauTrialInitialHTrace domain rootCount tEnd Q p k u =
      oneDimRadauTrialInitialHTrace domain rootCount tEnd Q p k v)
    (hlocal :
      (letI : Fact (Bornology.IsBounded
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
      let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
      let g := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k v
      ∀ i : Fin Q.time.slabCount,
        (∀ htLeft : Q.time.cut i.castSucc ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨Q.time.cut i.castSucc, htLeft⟩ =
            g ⟨Q.time.cut i.castSucc, htLeft⟩) →
        ∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
          ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
            f ⟨t, ht⟩ = g ⟨t, ht⟩)) :
    u = v := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
  let g := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k v
  have hvalue0 :
      (f ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩).value.val =
        (g ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩).value.val := hinitial
  have hinit : f ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩ =
      g ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩ := by
    have hinj : Function.Injective (SpatialH10.value :
        SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain →
          SpatialH10ValueDomain ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) := by
      intro x y hxy
      cases x with | mk xv =>
      cases y with | mk yv =>
      cases hxy
      rfl
    apply hinj
    apply Subtype.ext
    exact hvalue0
  have hpoint := slab_representatives_eq_on_Ioo_of_propagation Q.time f g hinit hlocal
  have hrepU : ∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
      ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
        f ⟨t, ht⟩ =
          (u.val.val : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t :=
    (oneDimRadauTrialContinuousRepresentative_iff domain rootCount tEnd Q p k u f).mp rfl
  have hrepV : ∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
      ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
        g ⟨t, ht⟩ =
          (v.val.val : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t :=
    (oneDimRadauTrialContinuousRepresentative_iff domain rootCount tEnd Q p k v g).mp rfl
  have hLp : u.val.val = v.val.val := by
    apply Lp.ext
    filter_upwards [hrepU, hrepV, ae_restrict_mem measurableSet_Ioo]
      with t hu hv ht
    have htGlobal : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ht.1.le, ht.2.le⟩
    calc
      (u.val.val : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t =
          f ⟨t, htGlobal⟩ := (hu htGlobal).symm
      _ = g ⟨t, htGlobal⟩ := hpoint t ht htGlobal
      _ = (v.val.val : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t :=
        hv htGlobal
  apply Subtype.ext
  apply Subtype.ext
  exact hLp

end SpaceTimeOptimality.Optimality
