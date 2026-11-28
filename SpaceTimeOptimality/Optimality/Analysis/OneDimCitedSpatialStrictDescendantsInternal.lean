module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSlabDescendantScaleInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismParentInternal

/-! Source A2x strict spatial descent on every fine descendant of each marked
old prism, expressed by containment in an actual first midpoint child of
both the fine and outgoing reduced old cells. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- In the one-dimensional dyadic forest, an actual fine prism's spatial
cells have both passed the first bisection of the two old cells. This is the
source strict-`T`/strict-`T⁺` condition, including every fine time descendant. -/
def OneDimSpaceTimeMesh.StrictSpatialDescendantsOnPatchInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (P U : OneDimSpaceTimeMesh domain roots tEnd) (M : Finset P.PrismTag) : Prop :=
  ∀ p ∈ M, ∀ q : U.PrismTag, P.ContainsPrismInternal U p q →
    (∃ side : Bool,
      (U.cellAtPrismTagInternal q).val.oneDimClosedCell ⊆
        ((P.cellAtPrismTagInternal p).val.midpointChild side).oneDimClosedCell) ∧
    (∃ side : Bool,
      (U.reducedCellInternal q.1 (U.cellAtPrismTagInternal q)).val.oneDimClosedCell ⊆
        ((P.reducedCellInternal p.1 (P.cellAtPrismTagInternal p)).val.midpointChild side).oneDimClosedCell)

/-- Every legal nested marked output satisfies the complete source A2x
strict-descent condition on all its spatial marks, for every fine prism in
the physical descendant patch. -/
theorem OneDimSpaceTimeMesh.nestedOutput_strictSpatialDescendants_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (P U : OneDimSpaceTimeMesh domain roots tEnd)
    (k : {q : ℕ // 2 ≤ q}) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c})
    (hadm : P.IsAdmissible Cgrad CrCFL)
    (Mt : Finset (Fin P.time.slabCount)) (Mx : Finset P.PrismTag)
    (hOut : P.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U) :
    P.StrictSpatialDescendantsOnPatchInternal U Mx := by
  intro p hp q hcontain
  have hbis := P.nestedMarkedOutput_inherited_bisections_internal
    k Cgrad CrCFL hadm Mt Mx hOut p hp q.1 hcontain.1
  obtain ⟨hf,hr,_⟩ := hbis
  have hchild := OneDimSpaceTimeMesh.markedPrism_child_bounds_internal
    p q hcontain.2 hf hr
  exact ⟨hchild.1,hchild.2.1⟩

/-- The strict-descent condition passes to any subset of spatial marks,
including the empty marking set. -/
theorem OneDimSpaceTimeMesh.strictSpatialDescendants_mono_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (P U : OneDimSpaceTimeMesh domain roots tEnd)
    {M N : Finset P.PrismTag} (hMN : M ⊆ N)
    (hN : P.StrictSpatialDescendantsOnPatchInternal U N) :
    P.StrictSpatialDescendantsOnPatchInternal U M := by
  intro p hp
  exact hN p (hMN hp)

end SpaceTimeOptimality.Optimality
