module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellIntegratedBestInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2LeafNodesInternal

/-! Spatial bisection subadditivity of the price of the actual selected fine
solution and original load, at every search address and time interval. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (n : PlaneNVBNode r)

theorem planeNVBSearchCellPrice_children_le_internal :
    planeNVBSearchCellPriceInternal I M j p x hx f K s (n.child false)+
      planeNVBSearchCellPriceInternal I M j p x hx f K s (n.child true)≤
      planeNVBSearchCellPriceInternal I M j p x hx f K s n := by
  let g := planeNVBSearchCellFineGradientInternal I M j p x hx f
  let h := fun m => a.searchCellMeasure_le_domain_internal m
  let B := fun m => a.nodeTriangle m
  let G := fun m => planeNVBSearchCellTimeEnergyInternal K s
    (planeNVBSearchCellErrorOperatorInternal (B m) (h m) ((B m).searchGradientProjectorInternal p.val)) g
  let F := fun m => planeNVBSearchCellTimeEnergyInternal K s
    (planeNVBSearchCellErrorOperatorInternal (B m) (h m) ((B m).searchValueProjectorInternal p.val)) f
  let A : PlaneNVBNode r → NNReal := fun m => ⟨volume.real (B m).triangle.closedInterior,(B m).area_pos_internal.le⟩
  have cost (m) : planeNVBSearchCellPriceInternal I M j p x hx f K s m=G m+A m*F m := rfl
  have eg : G (n.child false)+G (n.child true)≤G n :=
    planeNVBSearchCellIntegratedBest_internal K s (fun C => C.searchGradientProjectorInternal p.val)
      (B n) _ _ (h n) _ _ (a.nodeTriangle_child n false) (a.nodeTriangle_child n true)
      ((B n).searchCell_child_gradient_error_internal p.val) g
  have ef : F (n.child false)+F (n.child true)≤F n :=
    planeNVBSearchCellIntegratedBest_internal K s (fun C => C.searchValueProjectorInternal p.val)
      (B n) _ _ (h n) _ _ (a.nodeTriangle_child n false) (a.nodeTriangle_child n true)
      ((B n).searchCell_child_value_error_internal p.val) f
  have ha (d : Bool) : A (n.child d)≤A n := by
    change volume.real (a.nodeTriangle (n.child d)).triangle.closedInterior≤volume.real (a.nodeTriangle n).triangle.closedInterior
    rw [a.nodeTriangle_child,(a.nodeTriangle n).area_selectedChild_internal]
    linarith [(a.nodeTriangle n).area_pos_internal]
  rw [cost,cost,cost]
  calc
    _= (G (n.child false)+G (n.child true))+
        (A (n.child false)*F (n.child false)+A (n.child true)*F (n.child true)) := by ring
    _≤ G n + (A n*F (n.child false)+A n*F (n.child true)) :=
      add_le_add eg (add_le_add (mul_le_mul_of_nonneg_right (ha false) (by positivity))
        (mul_le_mul_of_nonneg_right (ha true) (by positivity)))
    _≤ G n+A n*F n := by
      rw [← mul_add]
      exact add_le_add (le_refl (G n)) (mul_le_mul_of_nonneg_left ef (show 0≤A n from bot_le))

end SpaceTimeOptimality.Optimality
