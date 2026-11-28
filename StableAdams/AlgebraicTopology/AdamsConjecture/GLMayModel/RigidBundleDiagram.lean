module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.StructureMaps
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockInclusion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual rigid GL bundle as a sectioned diagram, and its clause-(3) data

For a grade `J : Fin m → ℕ` (the rigid grade `Iv I`):

* `rigF J : RS m ⥤ SSet`: `V ↦ E_J^{Sv V} = (rigidGL m J (Sv V)).actionCat.singNerve`, a rigid arrow `f : S ⟶ T`
  acting by the actual rigid retraction onto its support followed by the actual rigid inclusion
  (`rigidRetrGL`, `rigidInclGL`); `rigF_map_incl`, `rigF_map_retr`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {m : ℕ} (J : Fin m → ℕ)

/-- The rigid support `{t | t + 1 ∈ c}` of a pointed finset. -/
abbrev svF (c : Finset (Fin (m + 1))) : Finset (Fin m) := Finset.univ.filter fun t => t.succ ∈ c

theorem svF_mono {c c' : Finset (Fin (m + 1))} (h : c ⊆ c') : svF c ⊆ svF c' := by
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact h ht

theorem svF_inter (c c' : Finset (Fin (m + 1))) : svF (c ∩ c') = svF c ∩ svF c' := by
  ext t; simp

theorem rigidRetrGL_self (A : Finset (Fin m)) : rigidRetrGL (I := J) A A = 𝟙 _ := by
  refine actBar_ext _ _ (fun k e t => Prod.ext (funext fun s => Subtype.ext ?_) rfl) (fun _ _ _ => rfl)
  change (if decide (s ∈ A) then ((x0 e t).1 s).1 else sphBase (J s)) = ((x0 e t).1 s).1
  by_cases hA : s ∈ A
  · simp [hA]
  · simp [hA, val_eq_base_of_not_mem J hA ((x0 e t).1 s)]

set_option maxHeartbeats 4000000 in
/-- **The actual rigid GL bundle as a sectioned diagram** `V ↦ E_J^{Sv V}`. -/
def rigF : RS m ⥤ SSet.{0} where
  obj V := (rigidGL m J (svF V.carrier)).actionCat.singNerve
  map {S T} f := rigidRetrGL (I := J) (svF S.carrier) (svF f.supp) ≫ rigidInclGL (svF_mono f.le_tgt)
  map_id S := by
    change rigidRetrGL (I := J) (svF S.carrier) (svF S.carrier) ≫ rigidInclGL (svF_mono (subset_refl _)) = 𝟙 _
    rw [rigidRetrGL_self, Category.id_comp, rigidInclGL_refl]
  map_comp {S T W} f g := by
    refine actBar_ext _ _ (fun k e t => Prod.ext (funext fun s => Subtype.ext ?_) rfl) (fun _ _ _ => rfl)
    change (if decide (s ∈ svF (f.supp ∩ g.supp)) then ((x0 e t).1 s).1 else sphBase (J s)) =
      (if decide (s ∈ svF g.supp) then (if decide (s ∈ svF f.supp) then ((x0 e t).1 s).1 else sphBase (J s))
        else sphBase (J s))
    rw [svF_inter]
    by_cases hf : s ∈ svF f.supp <;> by_cases hg : s ∈ svF g.supp <;> simp [hf, hg]

theorem rigF_map_incl {S T : RS m} (h : S.carrier ⊆ T.carrier) :
    (rigF J).map (incl h) = rigidInclGL (I := J) (svF_mono h) := by
  change rigidRetrGL (I := J) (svF S.carrier) (svF S.carrier) ≫ rigidInclGL _ = _
  rw [rigidRetrGL_self, Category.id_comp]

theorem rigF_map_retr {S T : RS m} (h : T.carrier ⊆ S.carrier) :
    (rigF J).map (retr h) = rigidRetrGL (I := J) (svF S.carrier) (svF T.carrier) := by
  change rigidRetrGL (I := J) (svF S.carrier) (svF T.carrier) ≫ rigidInclGL (svF_mono (subset_refl _)) = _
  rw [rigidInclGL_refl, Category.comp_id]

end StableAdams.SectionedFibrationClassification.FracQ
