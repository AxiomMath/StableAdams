module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.PermutativeFunctorSectionMaps
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.PermutativeFunctorEmbedding
public import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# `zRigHomC`, part 3: naturality in the rigid category and the map of Γ-spaces with rigid sections
-/

universe v

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
 StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve


variable {P Q : GradedPermCat (Over ZB)} (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over ZB))
  (hDP : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (hRP : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S))
  (hDQ : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN Q J)) (hRQ : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN Q J S))
  (F : GradedPermCat.Hom P Q)
variable (hpP : P.BasepointFixed) (hpQ : Q.BasepointFixed)
variable (E : C.FullSubcategory ⥤ SSet.{v})
variable (hT : C ptSimp) (e : (E.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (e' : (E.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))

theorem zRigC_natural (n : ℕ) (I : Vec n) {S T : RS n} (g : S ⟶ T) :
    (normSec C E hRP hpP n I).map g ≫
        (collapseF (I = zv (FinPt.of n))).map (E.map (homRCC C hRP hRQ F (vecI I) (nz T.carrier))) =
      (collapseF (I = zv (FinPt.of n))).map (E.map (homRCC C hRP hRQ F (vecI I) (nz S.carrier))) ≫
        (normSec C E hRQ hpQ n I).map g :=
  ((collapseF (I = zv (FinPt.of n))).map_comp _ _).symm.trans
    ((congrArg (collapseF (I = zv (FinPt.of n))).map ((E.map_comp _ _).symm.trans
      ((congrArg E.map (homRCC_rigid C hRP hRQ F hpP hpQ (vecI I) g)).trans (E.map_comp _ _)))).trans
      ((collapseF (I = zv (FinPt.of n))).map_comp _ _))

variable (hcsP : ConstSymm P) (hcsQ : ConstSymm Q)

/-- **The map of Γ-spaces with rigid sections induced by `F`, on the domain `C`.** -/
def zRigHomC : RigSHom (normRigS C hDP E hT e hRP hpP hcsP) (normRigS C hDQ E hT e' hRQ hpQ hcsQ) where
  base := gradedHomCC C hDP hDQ F E hT e e'
  φ n I S := (collapseF (I = zv (FinPt.of n))).map (E.map (homRCC C hRP hRQ F (vecI I) (nz S.carrier)))
  φ_emb n I S := zRigC_emb C hDP hRP hDQ hRQ F hpP hpQ E hT e e' n I S
  φ_natural n I _ _ g := zRigC_natural C hRP hRQ F hpP hpQ E n I g

end StableAdams.ArithmeticFractureSquare.PointNerve
