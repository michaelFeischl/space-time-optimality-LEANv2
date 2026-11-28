module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2Conformity

/-!
# Conforming planar NVB V2 forest meshes

The underlying raw finite tree selection remains unrestricted. The subtype
records exactly physical face-to-face conformity of its leaf triangles.
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- Every physically conforming finite leaf selection of one fixed tagged forest. -/
def PlaneNVBMeshV2 (Ω : Set NVBPlane) (r : ℕ)
    (a : PlaneNVBInitialV2 Ω r) : Type :=
  {M : PlaneNVBRawForestMeshV2 a // M.IsConforming}

end SpaceTimeOptimality.Optimality
