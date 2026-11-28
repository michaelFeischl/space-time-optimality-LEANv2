module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsOneStepAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsSpatialStepAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsTemporalStepAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeAdmissibilityInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinement
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionStep
public import SpaceTimeOptimality.Optimality.Semantics.EqualChildSlab
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import Mathlib.Logic.Relation

/-!
# One-dimensional space-time refinement histories

An elementary spatial step bisects exactly one current spatial leaf on one
unchanged time slab. An elementary temporal step divides exactly one slab into
the source's equal children, keeps every other slab mesh, and lets each new
child independently refine its inherited parent mesh. Admissibility is checked
separately on the final mesh.
-/

