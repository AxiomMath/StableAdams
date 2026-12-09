module

public import StableAdams.AlgebraicTopology.Picard.GammaSpace.Normalization
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.GammaNormalize

noncomputable section
universe u
open StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.Collapse

variable {X Y Z : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}}

theorem zeroSub_nat (η : X ⟶ Y) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    zeroSub X n ≤ (zeroSub Y n).preimage (η.app n) := by
  rintro U _ ⟨z, rfl⟩
  refine ⟨(η.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).app U z, ?_⟩
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (η.naturality (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n)) U) z).symm

def normalizeNat (η : X ⟶ Y) : normalizeFunctor X ⟶ normalizeFunctor Y where
  app n := StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar.collMapPt (η.app n) (zeroSub_nat η n)
  naturality m n f := NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun x => by
    induction x using Quotient.inductionOn with
    | h x =>
      cases x with
      | none => rfl
      | some z =>
        change Quotient.mk _ (some ((η.app n).app U ((X.map f).app U z))) =
          Quotient.mk _ (some ((Y.map f).app U ((η.app m).app U z)))
        exact congrArg (fun w => Quotient.mk _ (some w))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality f) U) z)))

def normalizeMap (η : X ⟶ Y) : normalize X ⟶ normalize Y :=
  ObjectProperty.homMk (normalizeNat η)

theorem quotient_natural (η : X ⟶ Y) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (quotientMap X).app n ≫ PtSSet.toSSet.map ((normalizeNat η).app n) =
      η.app n ≫ (quotientMap Y).app n :=
  coll_collMap (η.app n) (zeroSub_nat η n)

end
end StableAdams.PicardGammaSpace.GammaNormalize
