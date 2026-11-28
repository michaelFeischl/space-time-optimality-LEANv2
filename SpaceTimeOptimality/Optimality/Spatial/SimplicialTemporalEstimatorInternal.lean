module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalEstimatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.HDProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal

/-! Temporal indicators of the computed Radau solution on varying physical
simplicial meshes. Both the stage coefficients and the indicators are unique. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem solvedIndicators {α β : Type*} {E : α → Prop} {R : α → β → Prop}
    (hu : ∃! x, E x) (hη : ∀ x, E x → ∃! y, R x y) :
    ∃! z : α × β, E z.1 ∧ R z.1 z.2 := by
  obtain ⟨x,hx,hxu⟩ := hu
  obtain ⟨y,hy,hyu⟩ := hη x hx
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  rintro ⟨x',y'⟩ ⟨hx',hy'⟩
  obtain rfl := hxu x' hx'
  exact Prod.ext rfl (hyu y' hy')

private theorem slabIndicators
    {n : {d : ℕ // 0<d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] {T : {t : ℝ // 0<t}}
    {I₀ I : TimePartition T} {j : ℕ} (hI : I₀.IsEqualMSectionRefinement ⟨j+2,by omega⟩ I)
    {A B : Fin I.slabCount → Submodule ℝ (SpatialH10 n Ω)} {x : SpatialH10 n Ω}
    {f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))}
    (hf : HeatModelLoadHasInitialH1 n Ω T I₀ f)
    {P : Fin I.slabCount → PolynomialModule ℝ (SpatialH10 n Ω)}
    (hP : HeatPhysicalProjectedTimeEquationInternal n Ω I j A B x f P) :
    ∃! η : Fin I.slabCount → NNReal, ∀ i, IsHeatPhysicalTemporalIndicatorSqInternal n Ω I j i (P i) f (η i) := by
  obtain ⟨y,⟨hy,hdef⟩,huni⟩ :=
    heatPhysicalProjectedTime_temporalIndicators_existsUnique_internal n Ω I₀ I j hI A B x f hf P hP
  exact ⟨y,hy,fun y' hy' => huni y' ⟨hy',hdef⟩⟩

/-- The selected physical planar solution and its squared slab indicators
at every generated time level and arbitrary varying conforming NVB mesh. -/
theorem planeNVB_solvedTemporalIndicators_existsUnique_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I₀ I : TimePartition T) (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,by omega⟩ I)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,by decide⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,by decide⟩ Ω T I₀ f) :
    ∃! z : (Fin I.slabCount → PolynomialModule ℝ (SpatialH10 ⟨2,by decide⟩ Ω)) × (Fin I.slabCount → NNReal),
      HeatPhysicalProjectedTimeEquationInternal ⟨2,by decide⟩ Ω I j
        (fun i => planeNVBConformingFESubmoduleInternal p (M i))
        (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i)) x f z.1 ∧
      ∀ i, IsHeatPhysicalTemporalIndicatorSqInternal ⟨2,by decide⟩ Ω I j i (z.1 i) f (z.2 i) :=
  solvedIndicators (planeNVB_projectedTime_existsUnique_internal I M j p x hx f)
    (fun _ hP => slabIndicators hI hf hP)

/-- The selected physical tagged simplicial solution and its squared slab
indicators for arbitrary changing conforming active meshes in n≥3. -/
theorem hd_solvedTemporalIndicators_existsUnique_internal
    {n : {d : ℕ // 0<d}} {Ω : Opens (HDPoint n.val)} {r : ℕ} {F : HDInitial n.val r (Ω : Set (HDPoint n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (HDPoint n.val)))] {T : {t : ℝ // 0<t}}
    (I₀ I : TimePartition T) (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,by omega⟩ I)
    (hn : 3≤n.val) (M : Fin I.slabCount → HDRawForestMesh F) (hM : ∀ i,(M i).IsConforming)
    (p : {q : ℕ // 1≤q}) (x : SpatialH10 n Ω) (hx : x∈hdConformingFESubmoduleInternal (n:=n) p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T I₀ f) :
    ∃! z : (Fin I.slabCount → PolynomialModule ℝ (SpatialH10 n Ω)) × (Fin I.slabCount → NNReal),
      HeatPhysicalProjectedTimeEquationInternal n Ω I j
        (fun i => hdConformingFESubmoduleInternal (n:=n) p (M i))
        (fun i => hdConformingFESubmoduleInternal (n:=n) p (hdReducedSpatialInternal I M i)) x f z.1 ∧
      ∀ i, IsHeatPhysicalTemporalIndicatorSqInternal n Ω I j i (z.1 i) f (z.2 i) :=
  solvedIndicators (hd_projectedTime_existsUnique_internal I hn M hM j p x hx f)
    (fun _ hP => slabIndicators hI hf hP)

end SpaceTimeOptimality.Optimality
