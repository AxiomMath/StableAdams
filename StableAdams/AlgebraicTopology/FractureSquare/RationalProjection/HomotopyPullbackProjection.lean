module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
universe w v u

namespace StableAdams.RankOneFiberDegree

def homotopyPullbackSourceProjection {Y B C : Type u} [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace C] (r : C(Y, B)) (l : C(C, B)) : C(hoPullback r l, Y) :=
  ⟨fun z => z.1.2.1.1, by fun_prop⟩

def cospanSourceProjection {J : Type w} [Category.{v} J] (D : CospanDiag.{w, v, u} J) :
    D.hoPbFunctor ⟶ D.Y where
  app j := TopCat.ofHom (homotopyPullbackSourceProjection (D.r.app j).hom (D.l.app j).hom)
  naturality _ _ _ := by ext z; rfl

theorem cospanSourceProjection_natural {J : Type w} [Category.{v} J]
    {D D' : CospanDiag.{w, v, u} J} (F : CospanDiagHom D D') :
    F.hoPbNat ≫ cospanSourceProjection D' = cospanSourceProjection D ≫ F.a := by
  ext j z
  rfl

variable {A B A' B' : RigSObj.{u}} (κ : A ⟶ B) (n : ℕ) (J : Vec n)

def afsRationalSourceSectionMap (S : RS n) :
    ((afsObj κ).X.sec n J).obj S ⟶
      TopCat.toSSet.obj (SSet.toTop.obj (ratCompletionFunctor.obj ((A.X.sec n J).obj S))) :=
  TopCat.toSSet.map ((cospanSourceProjection (afsCospan κ)).app (RigC.mk ⟨n, J, S⟩))

theorem afsRationalSourceSectionMap_naturality {S T : RS n} (r : S ⟶ T) :
    ((afsObj κ).X.sec n J).map r ≫ afsRationalSourceSectionMap κ n J T =
      afsRationalSourceSectionMap κ n J S ≫
        TopCat.toSSet.map (SSet.toTop.map (ratCompletionFunctor.map ((A.X.sec n J).map r))) := by
  have h := (cospanSourceProjection (afsCospan κ)).naturality ((PtDiag.rigF n J).map r)
  exact (TopCat.toSSet.map_comp _ _).symm.trans
    ((congrArg TopCat.toSSet.map h).trans (TopCat.toSSet.map_comp _ _))

theorem afsRationalSourceSectionMap_square {κ' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (sq : a ≫ κ' = κ ≫ b) (S : RS n) :
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (afsHom a b sq) n J).app S ≫ afsRationalSourceSectionMap κ' n J S =
      afsRationalSourceSectionMap κ n J S ≫
        TopCat.toSSet.map (SSet.toTop.map (ratCompletionFunctor.map ((StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat a n J).app S))) := by
  have h := congrArg (fun t => t.app (RigC.mk ⟨n, J, S⟩))
    (cospanSourceProjection_natural (ratArrowCospanHom (PsiMap a) (PsiMap b) (psi_sq sq)))
  simp only [NatTrans.comp_app] at h
  exact (TopCat.toSSet.map_comp _ _).symm.trans
    ((congrArg TopCat.toSSet.map h).trans (TopCat.toSSet.map_comp _ _))

end StableAdams.RankOneFiberDegree
