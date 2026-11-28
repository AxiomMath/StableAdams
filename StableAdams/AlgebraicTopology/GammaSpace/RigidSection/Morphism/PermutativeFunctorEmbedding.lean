module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.PermutativeFunctorSectionMaps
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# `zRigHomC`, part 2: the section maps commute with the embeddings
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
variable (hcsP : ConstSymm P) (hcsQ : ConstSymm Q)

theorem zRigC_emb (n : ℕ) (I : Vec n) (S : RS n) :
    (collapseF (I = zv (FinPt.of n))).map (E.map (homRCC C hRP hRQ F (vecI I) (nz S.carrier))) ≫
        normEmb C hDQ E hT e' hRQ hpQ n I S =
      normEmb C hDP E hT e hRP hpP n I S ≫ (gradedHomCC C hDP hDQ F E hT e e').fiberMap n I :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    have h := congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app (E.map φ) k) : _ → _) x)
      (homRCC_insCF C hDP hRP hDQ hRQ F hpP hpQ (vecI I) (nz S.carrier))
    simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact Subtype.ext (congrArg (Quot.mk _) (congrArg (Sigma.mk I) h)))

end StableAdams.ArithmeticFractureSquare.PointNerve
