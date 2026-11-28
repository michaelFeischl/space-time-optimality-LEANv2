module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismParentSumsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSlabDescendantScaleInternal

/-! Fixed coarse trial on actual space-time descendants, for general and
marked interval refinements. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {P U : OneDimSpaceTimeMesh domain roots tEnd}
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
  (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
  (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))

/-- The fine spatial indicator on the complete physical descendant set of a
chosen coarse prism patch. The trial and load are explicit. -/
@[expose] noncomputable def oneDimRadauSpatialDescendantPatchInternal
    (P U : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (M : Finset P.PrismTag) : ℝ :=
  letI := Classical.propDecidable
  Real.sqrt (∑ s ∈ Finset.univ.filter (fun s => ∃ t ∈ M, P.ContainsPrismInternal U t s),
    oneDimRadauPrismTagSqInternal U p k v f s)

private theorem patch_le_of_local (href : P.Reachable k U) (M : Finset P.PrismTag) {r : ℝ} (hr : 0 ≤ r)
    (hl : ∀ t ∈ M,
      (∑ j : U.time.descendantSlabsInternal P.time t.1,
        oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val (P.cellAtPrismTagInternal t).val f) ≤
        r*oneDimRadauPrismTagSqInternal P p k u f t) :
    oneDimRadauSpatialDescendantPatchInternal P U p k v f M ≤
      Real.sqrt r * Real.sqrt (∑ t ∈ M, oneDimRadauPrismTagSqInternal P p k u f t) := by
  classical
  have hsum := Finset.sum_le_sum hl
  rw [← Finset.mul_sum] at hsum
  calc
    _ = _ := (congrArg Real.sqrt (oneDimRadauSpatialDescendantSum_patch_internal P U p k href v f M)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsum
    _ = _ := Real.sqrt_mul hr _

/-- Every fixed trial on every reachable interval refinement has a
nonincreasing spatial estimator over all descendants of any coarse patch. -/
theorem oneDimRadauSpatial_fixedTrial_monotone_internal (href : P.Reachable k U)
    (he : v.val.val = u.val.val) (M : Finset P.PrismTag) :
    oneDimRadauSpatialDescendantPatchInternal P U p k v f M ≤
      Real.sqrt (∑ t ∈ M, oneDimRadauPrismTagSqInternal P p k u f t) := by
  have h := patch_le_of_local p k u v f href M zero_le_one (fun t _ => by
    apply oneDimRadauSpatialIndicatorSq_descendants_le_of_sizes_internal p k href u v he
      t.1 (P.cellAtPrismTagInternal t) f 1 zero_le_one le_rfl
    intro j hj C hc
    obtain ⟨hf,hext,hint⟩ := OneDimSpaceTimeMesh.reachable_subcell_endpoint_sizes_internal k href t j C hj hc
    simp only [one_mul]
    refine ⟨hf,?_⟩
    split
    · exact hext
    · exact hint (by assumption))
  simpa only [Real.sqrt_one,one_mul] using h

/-- For the actual nested algorithm output, the fixed-trial spatial estimator
on the descendants of any subset of its marked prisms decreases by 1/√2. -/
theorem oneDimRadauSpatial_fixedTrial_marked_internal
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (hadm : P.IsAdmissible Cgrad CrCFL) (Mt : Finset (Fin P.time.slabCount)) (Mx : Finset P.PrismTag)
    (hOut : P.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U) (href : P.Reachable k U)
    (he : v.val.val = u.val.val) (M : Finset P.PrismTag) (hm : M ⊆ Mx) :
    oneDimRadauSpatialDescendantPatchInternal P U p k v f M ≤
      Real.sqrt (1/2 : ℝ) * Real.sqrt (∑ t ∈ M, oneDimRadauPrismTagSqInternal P p k u f t) := by
  apply patch_le_of_local p k u v f href M (by norm_num : (0 : ℝ) ≤ 1/2)
  intro t ht
  apply oneDimRadauSpatialIndicatorSq_descendants_le_of_sizes_internal p k href u v he
    t.1 (P.cellAtPrismTagInternal t) f (1/2) (by norm_num) (by norm_num)
  intro j hj C hc
  obtain ⟨hf,hext,hint⟩ := P.nestedMarkedOutput_subcell_half_sizes_internal k Cgrad CrCFL hadm Mt Mx hOut t (hm ht) j C hj hc
  simp only [one_div,inv_mul_eq_div]
  refine ⟨hf,?_⟩
  split
  · exact hext
  · exact hint (by assumption)

/-- Each actual nested output can evaluate the original coarse trial on the
fine mesh and simultaneously satisfies both patch inequalities, including
all legal spatial markings and the empty patch. -/
theorem oneDimRadauSpatial_nested_fixedTrial_patch_estimates_internal
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (hadm : P.IsAdmissible Cgrad CrCFL) (Mt : Finset (Fin P.time.slabCount)) (Mx : Finset P.PrismTag)
    (hOut : P.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U) :
    ∃ v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k, v.val.val = u.val.val ∧
      (∀ M : Finset P.PrismTag, oneDimRadauSpatialDescendantPatchInternal P U p k v f M ≤
        Real.sqrt (∑ t ∈ M, oneDimRadauPrismTagSqInternal P p k u f t)) ∧
      ∀ M : Finset P.PrismTag, M ⊆ Mx → oneDimRadauSpatialDescendantPatchInternal P U p k v f M ≤
        Real.sqrt (1/2 : ℝ) * Real.sqrt (∑ t ∈ M, oneDimRadauPrismTagSqInternal P p k u f t) := by
  obtain ⟨W,hw,href,_⟩ := P.exists_nestedMarkedRefinement_internal k Cgrad CrCFL hadm Mt Mx
  have heq := (P.existsUnique_nestedMarkedOutput_internal k Cgrad CrCFL Mt Mx).unique hw hOut
  subst W
  obtain ⟨w,he,_⟩ := oneDimRadauTrial_existsUnique_on_refinement_internal p k href u
  exact ⟨w,he,oneDimRadauSpatial_fixedTrial_monotone_internal p k u w f href he,
    oneDimRadauSpatial_fixedTrial_marked_internal p k u w f Cgrad CrCFL hadm Mt Mx hOut href he⟩

end SpaceTimeOptimality.Optimality
