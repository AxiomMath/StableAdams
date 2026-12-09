module

public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization
open StableAdams.ArithmeticFractureSquare.MonadResolution

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime]

def plRationalSourceSectionMap (G : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n) :
    ((componentwisePLocalization p G).X.sec n J).obj S ⟶ TopCat.toSSet.obj (rationalRealization.obj
      (TopCat.toSSet.obj (SSet.toTop.obj ((G.X.sec n J).obj S)))) :=
  TopCat.toSSet.map (TopCat.ofHom
    (pURationalSourceProjection p (TopCat.toSSet.obj (SSet.toTop.obj ((G.X.sec n J).obj S)))))

theorem plRationalSourceSectionMap_naturality (G : RigSObj.{u}) (n : ℕ) (J : Vec n)
    {S T : RS n} (r : S ⟶ T) :
    ((componentwisePLocalization p G).X.sec n J).map r ≫ plRationalSourceSectionMap p G n J T =
      plRationalSourceSectionMap p G n J S ≫ TopCat.toSSet.map
        (rationalRealization.map (TopCat.toSSet.map (SSet.toTop.map ((G.X.sec n J).map r)))) := by
  exact (TopCat.toSSet.map_comp _ _).symm.trans
    ((congrArg TopCat.toSSet.map (TopCat.hom_ext
      (pURationalSourceProjection_natural p
        (TopCat.toSSet.map (SSet.toTop.map ((G.X.sec n J).map r)))))).trans
      (TopCat.toSSet.map_comp _ _))

variable {A G G' : RigSObj.{u}} (f : A ⟶ G) (η : G ⟶ G')
  (β : Psi G' ⟶ Psi G ⋙ completionFunctor p)
  (hβ : PsiMap η ≫ β = Functor.whiskerLeft (Psi G) (completionUnitNatTrans p))

theorem cmpCospan_rationalSource (j : RigC.{u}) :
    (cmpCospan p f η β hβ).a.app j =
      SSet.toTop.map (ratCompletionFunctor.map
        ((PsiMap f).app j ≫ sSetTopAdj.unit.app ((Psi G).obj j))) := by
  change SSet.toTop.map (ratCompletionFunctor.map (𝟙 _)) ≫
      (SSet.toTop.map (ratCompletionFunctor.map ((PsiMap f).app j)) ≫
        SSet.toTop.map (ratCompletionFunctor.map (sSetTopAdj.unit.app ((Psi G).obj j)))) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp, Functor.map_comp]

theorem cmpHom_rationalSourceSectionMap_square (n : ℕ) (J : Vec n) (S : RS n) :
    (secNat (cmpHom p f η β hβ) n J).app S ≫ plRationalSourceSectionMap p G n J S =
      afsRationalSourceSectionMap (f ≫ η) n J S ≫
        TopCat.toSSet.map (rationalRealization.map
          ((secNat f n J).app S ≫ sSetTopAdj.unit.app ((G.X.sec n J).obj S))) := by
  have h := congrArg (fun t => t.app (RigC.mk ⟨n, J, S⟩))
    (cospanSourceProjection_natural (cmpCospan p f η β hβ))
  simp only [NatTrans.comp_app, cmpCospan_rationalSource] at h
  exact (TopCat.toSSet.map_comp _ _).symm.trans
    ((congrArg TopCat.toSSet.map h).trans (TopCat.toSSet.map_comp _ _))

end StableAdams.RankOneFiberDegree
