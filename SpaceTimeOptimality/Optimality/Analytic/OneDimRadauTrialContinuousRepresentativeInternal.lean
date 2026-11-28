module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialGlobalLpIntersection
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Uniqueness of the continuous representative of a global Radau trial `L²(V)` class. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A trial class has exactly one continuous `V`-valued representative on
`[0,T]` agreeing with its global `L²(0,T;V)` class almost everywhere. -/
theorem oneDimRadauTrial_continuousRepresentative_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
    ∃! f : ContinuousMap (Icc (0 : ℝ) tEnd.val)
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      ∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨t, ht⟩ = (u.val.val : ℝ →
            SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  obtain ⟨f, hf⟩ := u.property
  refine ⟨f, hf, ?_⟩
  intro g hg
  let f' : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain :=
    fun t => if ht : t ∈ Icc (0 : ℝ) tEnd.val then f ⟨t, ht⟩ else 0
  let g' : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain :=
    fun t => if ht : t ∈ Icc (0 : ℝ) tEnd.val then g ⟨t, ht⟩ else 0
  have hfcont : ContinuousOn f' (Icc (0 : ℝ) tEnd.val) := by
    apply (continuousOn_iff_continuous_domRestrict).2
    have hval : (Icc (0 : ℝ) tEnd.val).domRestrict f' = (f : Icc (0 : ℝ) tEnd.val → _) := by
      funext ⟨t, ht⟩
      have ht' : 0 ≤ t ∧ t ≤ tEnd.val := ht
      simp [Set.domRestrict, f', Set.mem_Icc, ht']
    rw [hval]
    exact f.continuous
  have hgcont : ContinuousOn g' (Icc (0 : ℝ) tEnd.val) := by
    apply (continuousOn_iff_continuous_domRestrict).2
    have hval : (Icc (0 : ℝ) tEnd.val).domRestrict g' = (g : Icc (0 : ℝ) tEnd.val → _) := by
      funext ⟨t, ht⟩
      have ht' : 0 ≤ t ∧ t ≤ tEnd.val := ht
      simp [Set.domRestrict, g', Set.mem_Icc, ht']
    rw [hval]
    exact g.continuous
  have hfg_ae : f' =ᵐ[volume.restrict (Ioo 0 tEnd.val)] g' := by
    filter_upwards [hf, hg, ae_restrict_mem measurableSet_Ioo] with t hft hgt ht
    have htcc : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ht.1.le, ht.2.le⟩
    simp only [f', g', dif_pos htcc]
    exact (hft htcc).trans (hgt htcc).symm
  have hIoo : EqOn f' g' (Ioo (0 : ℝ) tEnd.val) :=
    Measure.eqOn_Ioo_of_ae_eq volume hfg_ae
      (hfcont.mono Ioo_subset_Icc_self)
      (hgcont.mono Ioo_subset_Icc_self)
  have hIcc : EqOn f' g' (Icc (0 : ℝ) tEnd.val) := by
    apply hIoo.of_subset_closure hfcont hgcont Ioo_subset_Icc_self
    rw [closure_Ioo (ne_of_lt tEnd.property)]
  apply ContinuousMap.ext
  intro ⟨t, ht⟩
  have ht' : 0 ≤ t ∧ t ≤ tEnd.val := ht
  simpa [f', g', Set.mem_Icc, ht'] using (hIcc ht).symm

end SpaceTimeOptimality.Optimality
