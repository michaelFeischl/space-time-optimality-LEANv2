module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningFEInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedSpatial
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedTimeSolveInternal

/-! The global heat collocation solve on varying planar conforming NVB meshes
and on a fixed conforming higher-dimensional tagged mesh. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (I : TimePartition T)
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

/-- Arbitrary time partition and arbitrary conforming planar spatial mesh per
slab. The final node uses the actual common coarsening with the next slab. -/
theorem planeNVB_projectedTime_existsUnique_internal
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (M : Fin I.slabCount → Mesh)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,by decide⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    ∃! P, HeatPhysicalProjectedTimeEquationInternal ⟨2,by decide⟩ Ω I j
      (fun i => planeNVBConformingFESubmoduleInternal p (M i))
      (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i)) x f P := by
  apply heatPhysicalProjectedTime_existsUnique_internal _ _ _ _ _ _
    (fun i => planeNVBConformingFESubmodule_finiteDimensional_internal p (M i))
  · intro i
    unfold planeNVBReducedSpatialInternal
    split
    · exact (planeNVBCommonCoarseningFESubmodule_le_internal p _ _).1
    · exact le_rfl
  · intro i l hil
    have he := congrArg (fun q : Fin (I.slabCount+1) => q.val) hil
    change i.val+1=l.val at he
    have hi : i.val+1<I.slabCount := he ▸ l.isLt
    have hl : (⟨i.val+1,hi⟩ : Fin I.slabCount)=l := Fin.ext he
    rw [planeNVBReducedSpatialInternal,dif_pos hi,hl]
    exact (planeNVBCommonCoarseningFESubmodule_le_internal p _ _).2
  · exact (Set.ext_iff.mp (planeNVBConformingFESubmodule_coe_internal p _) x).mpr hx

theorem hd_fixedMesh_projectedTime_existsUnique_internal
    {n : {d : ℕ // 0<d}} {U : Opens (HDPoint n.val)} {F : HDInitial n.val r (U : Set (HDPoint n.val))}
    [Fact (Bornology.IsBounded (U : Set (HDPoint n.val)))] (M : HDRawForestMesh F) (hM : M.IsConforming)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 n U) (hx : x∈hdConformingFESubmoduleInternal (n:=n) p M)
    (f : Lp (SpatialL2 n U) 2 (volume.restrict (Ioo 0 T.val))) :
    ∃! P, HeatPhysicalProjectedTimeEquationInternal n U I j
      (fun _ => hdConformingFESubmoduleInternal (n:=n) p M)
      (fun _ => hdConformingFESubmoduleInternal (n:=n) p M) x f P :=
  heatPhysicalProjectedTime_existsUnique_internal n U I j _ _
    (fun _ => hdConformingFESubmodule_finiteDimensional_internal p M hM) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) x hx f

end SpaceTimeOptimality.Optimality
