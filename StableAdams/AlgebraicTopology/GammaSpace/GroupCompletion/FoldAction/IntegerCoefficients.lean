module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.HomologyIso
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open scoped Simplicial

namespace StableAdams.McDuffSegalGroupCompletion

def integralActH (B : GammaSpace.{1}) (hB : B.IsSpecial)
    (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ) :
    SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) integralCoefficient q ⟶
      SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) integralCoefficient q :=
  have := isIso_integral_homologyMap_of_weak (B.segalMap 2) (hB 2) q
  SSet.homologyMap (inclV _ v) integralCoefficient q ≫
    inv (SSet.homologyMap (B.segalMap 2) integralCoefficient q) ≫
      SSet.homologyMap (foldB B) integralCoefficient q

theorem integralActH_comparison (B : GammaSpace.{1}) (hB : B.IsSpecial)
    (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ) :
    integerRestriction.map (actH (ULift.{1} ℤ) B hB v q) ≫
      (integralHomologyIso (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) q).hom =
    (integralHomologyIso (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) q).hom ≫
      integralActH B hB v q := by
  have := isIso_homologyMap_of_weak (ULift.{1} ℤ) (B.segalMap 2) (hB 2) q
  have := isIso_integral_homologyMap_of_weak (B.segalMap 2) (hB 2) q
  have hs := integralHomologyIso_natural (B.segalMap 2) q
  have hi := integralHomologyIso_natural (inclV _ v) q
  have hf := integralHomologyIso_natural (foldB B) q
  have hinv :
      inv (integerRestriction.map (SSet.homologyMap (B.segalMap 2) liftedIntegerCoefficient q)) ≫
        (integralHomologyIso (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 2))) q).hom =
      (integralHomologyIso (SSetPow (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) 2) q).hom ≫
        inv (SSet.homologyMap (B.segalMap 2) integralCoefficient q) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hs, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  change integerRestriction.map
      (SSet.homologyMap (inclV _ v) liftedIntegerCoefficient q ≫
        inv (SSet.homologyMap (B.segalMap 2) liftedIntegerCoefficient q) ≫
          SSet.homologyMap (foldB B) liftedIntegerCoefficient q) ≫ _ =
    _ ≫ (SSet.homologyMap (inclV _ v) integralCoefficient q ≫
      inv (SSet.homologyMap (B.segalMap 2) integralCoefficient q) ≫
        SSet.homologyMap (foldB B) integralCoefficient q)
  simp only [Functor.map_comp, Functor.map_inv, Category.assoc]
  rw [hf, ← Category.assoc _ _ (SSet.homologyMap (foldB B) integralCoefficient q),
    hinv, Category.assoc, ← Category.assoc, hi, Category.assoc]

end StableAdams.McDuffSegalGroupCompletion
