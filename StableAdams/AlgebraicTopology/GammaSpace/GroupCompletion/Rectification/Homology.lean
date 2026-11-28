module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.AssociativeNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag

universe u

namespace StableAdams.McDuffSegalGroupCompletion

variable (R : Type u) [CommRing R]

variable (B : GammaSpace.{u})

def eH (hB : B.IsSpecial) (q : ℕ) : (SSet.homology (U (AB B)) (ModuleCat.of R R) q : ModuleCat R) ≅
    SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) (ModuleCat.of R R) q :=
  have := isIso_homologyMap_of_weak R (UniverseGeneralGammaRectification.zR B) (UniverseGeneralGammaRectification.zR_weak B hB) q
  have := isIso_homologyMap_of_weak R (UniverseGeneralGammaRectification.zL B) (UniverseGeneralGammaRectification.zL_weak B) q
  (asIso (SSet.homologyMap (UniverseGeneralGammaRectification.zR B) (ModuleCat.of R R) q)).symm ≪≫ asIso (SSet.homologyMap (UniverseGeneralGammaRectification.zL B) (ModuleCat.of R R) q)

variable {A : GammaSpace.{u}} (hA : A.IsSpecial) {B} (hB : B.IsSpecial) (f : A ⟶ B)

theorem eH_natural (q : ℕ) :
    (eH R A hA q).hom ≫ SSet.homologyMap (PtSSet.toSSet.map (f.hom.app (FinPt.of 1))) (ModuleCat.of R R) q =
      SSet.homologyMap (PtSSet.toSSet.map (ABmap f).f) (ModuleCat.of R R) q ≫ (eH R B hB q).hom := by
  have := isIso_homologyMap_of_weak R (UniverseGeneralGammaRectification.zR A) (UniverseGeneralGammaRectification.zR_weak A hA) q
  have := isIso_homologyMap_of_weak R (UniverseGeneralGammaRectification.zR B) (UniverseGeneralGammaRectification.zR_weak B hB) q
  have h1 := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q) (UniverseGeneralGammaRectification.zL_natural f)
  have h2 := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q) (UniverseGeneralGammaRectification.zR_natural f)
  simp only [SSet.homologyMap_comp] at h1 h2
  have h3 : inv (SSet.homologyMap (UniverseGeneralGammaRectification.zR A) (ModuleCat.of R R) q) ≫
      SSet.homologyMap (PtSSet.toSSet.map ((WBmap f).f.hom.app (PiSegal.P 1))) (ModuleCat.of R R) q =
      SSet.homologyMap (PtSSet.toSSet.map (ABmap f).f) (ModuleCat.of R R) q ≫ inv (SSet.homologyMap (UniverseGeneralGammaRectification.zR B) (ModuleCat.of R R) q) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  simp only [eH, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  rw [← h1, ← Category.assoc, h3, Category.assoc]

end StableAdams.McDuffSegalGroupCompletion
