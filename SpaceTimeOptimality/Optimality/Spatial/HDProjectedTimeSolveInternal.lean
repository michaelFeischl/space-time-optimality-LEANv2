module

public import SpaceTimeOptimality.Optimality.Spatial.HDCommonCoarseningFEInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedTimeAmbientInternal

/-! The selected global heat solve with varying tagged simplicial meshes and
the genuine intersection of their physical trace spaces. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {n : {d : ℕ // 0<d}} {Ω : Opens (HDPoint n.val)} {r : ℕ}
    {F : HDInitial n.val r (Ω : Set (HDPoint n.val))} {T : {t : ℝ // 0<t}} (I : TimePartition T)

/-- The outgoing tagged forest uses the common split histories of the
two adjacent meshes, and equals the active mesh on the final slab. -/
def hdReducedSpatialInternal (M : Fin I.slabCount → HDRawForestMesh F) (i : Fin I.slabCount) : HDRawForestMesh F :=
  if h : i.val+1<I.slabCount then (M i).treeMeetInternal (M ⟨i.val+1,h⟩) else M i

/-- For any varying conforming active tagged meshes in dimension at least
three there is a unique global polynomial solve with the actual outgoing
intersection of the two finite element spaces. -/
theorem hd_projectedTime_existsUnique_internal
    [Fact (Bornology.IsBounded (Ω : Set (HDPoint n.val)))] (hn : 3≤n.val)
    (M : Fin I.slabCount → HDRawForestMesh F) (hM : ∀ i,(M i).IsConforming)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 n Ω)
    (hx : x∈hdConformingFESubmoduleInternal (n:=n) p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    ∃! P, HeatPhysicalProjectedTimeEquationInternal n Ω I j
      (fun i => hdConformingFESubmoduleInternal (n:=n) p (M i))
      (fun i => hdConformingFESubmoduleInternal (n:=n) p (hdReducedSpatialInternal I M i)) x f P := by
  apply heatPhysicalProjectedTime_existsUnique_internal _ _ _ _ _ _
    (fun i => hdConformingFESubmodule_finiteDimensional_internal p (M i) (hM i))
  · intro i
    unfold hdReducedSpatialInternal
    split
    · rw [HDRawForestMesh.treeMeet_conformingFE_eq_inf_internal (by omega)]; exact inf_le_left
    · exact le_rfl
  · intro i l hil
    have he := congrArg (fun q : Fin (I.slabCount+1) => q.val) hil
    change i.val+1=l.val at he
    have hi : i.val+1<I.slabCount := he ▸ l.isLt
    have hl : (⟨i.val+1,hi⟩ : Fin I.slabCount)=l := Fin.ext he
    rw [hdReducedSpatialInternal,dite_eq_left hi,hl,HDRawForestMesh.treeMeet_conformingFE_eq_inf_internal (by omega)]
    exact inf_le_right
  · exact hx

end SpaceTimeOptimality.Optimality
