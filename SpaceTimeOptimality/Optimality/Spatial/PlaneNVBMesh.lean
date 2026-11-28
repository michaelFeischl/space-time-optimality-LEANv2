module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshConformity

/-!
# Conforming planar NVB forest meshes

The underlying raw finite tree selection remains unrestricted. The subtype
records exactly physical face-to-face conformity of its leaf triangles.
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- Every physically conforming finite leaf selection of one fixed tagged forest. -/
def PlaneNVBMesh (Ω : Set NVBPlane) (r : ℕ)
    (a : PlaneNVBInitial Ω r) : Type :=
  {M : PlaneNVBRawForestMesh a // M.IsConforming}

end SpaceTimeOptimality.Optimality
