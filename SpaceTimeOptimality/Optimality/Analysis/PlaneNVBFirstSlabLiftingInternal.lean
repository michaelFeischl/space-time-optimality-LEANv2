module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferAmbientCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeEqualMSectionRefinementProperties

/-! The fixed first-initial-slab ramp on actual reachable planar meshes. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- No actual refined time slab straddles the original first cut. -/
theorem PlaneNVBSpaceTimeMeshV2.firstCut_slab_dichotomy_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {m : ℕ // 2 ≤ m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
    (q : Fin Q.time.slabCount) :
    Q.time.cut q.succ ≤
        P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ ∨
      P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ ≤
        Q.time.cut q.castSucc := by
  let first : Fin P.time.slabCount := ⟨0, P.time.slabCount_pos⟩
  have hc : P.time.cut first.succ ∈ Set.range Q.time.cut :=
    (P.time.cuts_subset_of_equalMSectionRefinement k Q.time
      (P.reachable_parent_internal reach).1) ⟨first.succ, rfl⟩
  obtain ⟨l, hl⟩ := hc
  by_cases h : q.succ ≤ l
  · left
    exact (Q.time.cut_strictMono.monotone h).trans_eq hl
  · right
    have hle : l ≤ q.castSucc := by
      change ¬ q.val + 1 ≤ l.val at h
      change l.val ≤ q.val
      omega
    exact hl ▸ Q.time.cut_strictMono.monotone hle

/-- The physical forest on every early fine slab refines the first initial
forest, including when the fine slab is not itself first. -/
theorem PlaneNVBSpaceTimeMeshV2.firstHistory_of_early_slab_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {m : ℕ // 2 ≤ m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
    (q : Fin Q.time.slabCount)
    (early : Q.time.cut q.succ ≤
      P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ) :
    ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt
        ((P.spatial ⟨0, P.time.slabCount_pos⟩).val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt ((Q.spatial q).val.refinement z.root) z.path := by
  let first : Fin P.time.slabCount := ⟨0, P.time.slabCount_pos⟩
  obtain ⟨i, hs, hr⟩ := (P.reachable_parent_internal reach).2 q
  have hq : Q.time.cut q.succ ∈ Q.time.slab q :=
    ⟨Q.time.cut_strictMono q.castSucc_lt_succ, le_rfl⟩
  have hfirst : Q.time.cut q.succ ∈ P.time.slab first := by
    change P.time.cut first.castSucc < Q.time.cut q.succ ∧
      Q.time.cut q.succ ≤ P.time.cut first.succ
    exact ⟨by rw [show P.time.cut first.castSucc = 0 from P.time.cut_zero]
              rw [← Q.time.cut_zero]
              exact Q.time.cut_strictMono (show (0 : Fin (Q.time.slabCount + 1)) < q.succ by
                change 0 < q.val + 1
                omega), early⟩
  have hi : i = first := by
    by_contra hne
    exact Set.disjoint_left.mp (P.time.slabs_disjoint i first hne) (hs hq) hfirst
  subst i
  exact (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp hr

/-- A fine slab lying wholly before the original first cut still carries
every initial finite-element function, even when it is not the first fine slab. -/
theorem PlaneNVBSpaceTimeMeshV2.firstFE_of_early_slab_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {m : ℕ // 2 ≤ m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
    (p : {d : ℕ // 1 ≤ d})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (q : Fin Q.time.slabCount)
    (early : Q.time.cut q.succ ≤
      P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ) :
    x ∈ planeNVBConformingFESpace p (Q.spatial q) :=
  PlaneNVBMeshV2.feSpace_subset_of_history_internal _ _ p
    (P.firstHistory_of_early_slab_internal Q k reach q early) hx

/-- Before the fixed first cut, the outgoing trace lies in the actual
common coarsening of the two adjacent physical spatial meshes. -/
theorem PlaneNVBSpaceTimeMeshV2.firstReducedFE_of_early_boundary_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {m : ℕ // 2 ≤ m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
    (p : {d : ℕ // 1 ≤ d})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (q : Fin Q.time.slabCount) (hnext : q.val + 1 < Q.time.slabCount)
    (early : Q.time.cut q.succ <
      P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ) :
    x ∈ planeNVBConformingFESpace p
      (planeNVBReducedSpatialInternal Q.time Q.spatial q) := by
  let qnext : Fin Q.time.slabCount := ⟨q.val + 1, hnext⟩
  have earlyNext : Q.time.cut qnext.succ ≤
      P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ := by
    rcases P.firstCut_slab_dichotomy_internal Q k reach qnext with h | h
    · exact h
    · have same : qnext.castSucc = q.succ := Fin.ext (by simp [qnext])
      have hbad : P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ ≤
          Q.time.cut q.succ := by simpa only [same] using h
      exact False.elim ((not_le_of_gt early) hbad)
  have h0 := P.firstHistory_of_early_slab_internal Q k reach q early.le
  have h1 := P.firstHistory_of_early_slab_internal Q k reach qnext earlyNext
  have hm : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt
        ((P.spatial ⟨0, P.time.slabCount_pos⟩).val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt
        (((Q.spatial q).commonCoarsening (Q.spatial qnext)).val.refinement z.root) z.path := by
    intro z hz
    exact ((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl z).mpr
      ⟨h0 z hz, h1 z hz⟩
  have hFE := PlaneNVBMeshV2.feSpace_subset_of_history_internal
    (P.spatial ⟨0, P.time.slabCount_pos⟩)
    ((Q.spatial q).commonCoarsening (Q.spatial qnext)) p hm hx
  simpa only [planeNVBReducedSpatialInternal, dif_pos hnext] using hFE

/-- The same fixed ramp has genuine degree-one polynomial pieces in the
active finite-element spaces of every reachable planar mesh. -/
theorem PlaneNVBSpaceTimeMeshV2.firstSlabRamp_active_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {m : ℕ // 2 ≤ m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
    (p : {d : ℕ // 1 ≤ d})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩)) :
    let b := P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ
    ∃ A : Fin Q.time.slabCount → PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω),
      (∀ q n, 1 < n → (A q).coeff n = 0) ∧
      (∀ q t, t ∈ Q.time.slab q →
        PolynomialModule.eval t (A q) ∈ planeNVBConformingFESpace p (Q.spatial q)) ∧
      (∀ q, PolynomialModule.eval (Q.time.cut q.succ) (A q) ∈
        planeNVBConformingFESpace p
          (planeNVBReducedSpatialInternal Q.time Q.spatial q)) ∧
      (∀ q t, t ∈ Icc (Q.time.cut q.castSucc) (Q.time.cut q.succ) →
        PolynomialModule.eval t (A q) = max (1 - t / b) 0 • x) := by
  classical
  intro b
  let W := PolynomialModule.single ℝ 0 x - PolynomialModule.single ℝ 1 (b⁻¹ • x)
  let A (q : Fin Q.time.slabCount) :=
    if Q.time.cut q.succ ≤ b then W else 0
  have hb : 0 < b := by
    dsimp [b]
    rw [← P.time.cut_zero]
    exact P.time.cut_strictMono
      (show (0 : Fin (P.time.slabCount + 1)) <
        (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ by
          change 0 < 1
          omega)
  have hW (t : ℝ) : PolynomialModule.eval t W = (1 - t / b) • x := by
    simp only [W, map_sub, PolynomialModule.eval_single, pow_zero, pow_one,
      one_smul, smul_smul, sub_smul, div_eq_mul_inv]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro q n hn
    dsimp [A]
    split_ifs
    · change (PolynomialModule.single ℝ 0 x).coeff n -
        (PolynomialModule.single ℝ 1 (b⁻¹ • x)).coeff n = 0
      simp only [PolynomialModule.coeff_single,
        Finsupp.single_eq_of_ne (show n ≠ (0:ℕ) by omega),
        Finsupp.single_eq_of_ne (show n ≠ (1:ℕ) by omega), sub_zero]
    · rfl
  · intro q t ht
    dsimp [A]
    split_ifs with early
    · rw [hW]
      have hxq := P.firstFE_of_early_slab_internal Q k reach p x hx q early
      rw [← planeNVBConformingFESubmodule_coe_internal] at hxq ⊢
      exact Submodule.smul_mem _ _ hxq
    · rw [map_zero]
      rw [← planeNVBConformingFESubmodule_coe_internal]
      exact Submodule.zero_mem _
  · intro q
    dsimp [A]
    by_cases early : Q.time.cut q.succ ≤ b
    · rw [if_pos early, hW]
      by_cases strict : Q.time.cut q.succ < b
      · have hnext : q.val + 1 < Q.time.slabCount := by
          by_contra h
          have hlast : q.succ = Fin.last Q.time.slabCount := Fin.ext (by
            change q.val + 1 = Q.time.slabCount
            omega)
          have hbT : b ≤ T.val := by
            dsimp [b]
            rw [← P.time.cut_last]
            exact P.time.cut_strictMono.monotone (Fin.le_last _)
          have hqT : Q.time.cut q.succ = T.val := by
            rw [hlast]
            simpa only [Fin.last] using Q.time.cut_last
          exact (not_lt_of_ge hbT) (hqT ▸ strict)
        have hxred := P.firstReducedFE_of_early_boundary_internal
          Q k reach p x hx q hnext strict
        rw [← planeNVBConformingFESubmodule_coe_internal] at hxred ⊢
        exact Submodule.smul_mem _ _ hxred
      · have heq : Q.time.cut q.succ = b := le_antisymm early (le_of_not_gt strict)
        rw [heq, show 1 - b / b = 0 by field_simp; ring, zero_smul]
        rw [← planeNVBConformingFESubmodule_coe_internal]
        exact Submodule.zero_mem _
    · rw [if_neg early, map_zero]
      rw [← planeNVBConformingFESubmodule_coe_internal]
      exact Submodule.zero_mem _
  · intro q t ht
    dsimp [A]
    rcases P.firstCut_slab_dichotomy_internal Q k reach q with early | late
    · rw [if_pos early, hW, max_eq_left]
      exact sub_nonneg.mpr ((div_le_one hb).mpr (ht.2.trans early))
    · have hnot : ¬ Q.time.cut q.succ ≤ b := by
        have hs := Q.time.cut_strictMono q.castSucc_lt_succ
        exact not_le.mpr (lt_of_le_of_lt late hs)
      rw [if_neg hnot, map_zero,
        max_eq_right, zero_smul]
      exact sub_nonpos.mpr ((one_le_div hb).mpr (late.trans ht.1))

end SpaceTimeOptimality.Optimality
