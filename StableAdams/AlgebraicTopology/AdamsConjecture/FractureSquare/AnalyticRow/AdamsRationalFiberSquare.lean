module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop

noncomputable section

namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

theorem actualAdams_replacedRationalFibre_homology_square (R : Type 1) [CommRing R]
    (k n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj
      (((afsObj (kapAn p E eP eS eE e₁ e₃)).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj
      (((RF.obj (afsObj (kapAn p E eP eS eE e₁ e₃))).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj
      (((hatAn p E eP eS eE e₁).X.sec n J).obj (zeroRS n)))]
    (x x' : SSet.toTop.obj
      (((afsObj (kapAn p E eP eS eE e₁ e₃)).X.sec n J).obj (zeroRS n)))
    (y y' : SSet.toTop.obj
      (((RF.obj (afsObj (kapAn p E eP eS eE e₁ e₃))).X.sec n J).obj (zeroRS n)))
    (z z' : rationalSourceRealization.obj
      (((hatAn p E eP eS eE e₁).X.sec n J).obj (zeroRS n))) :
    anchoredReplacedFibreHomologyMap R k (psiAFSTop p E eP eS eE e₁ e₃) n J S y y' ≫
      replacedAFSRationalFibreHomologyMap R k (kapAn p E eP eS eE e₁ e₃) n J S x' y' z' =
    replacedAFSRationalFibreHomologyMap R k (kapAn p E eP eS eE e₁ e₃) n J S x y z ≫
      anchoredHomotopyFibreMap R k (rationalSourceSectionMap (psiHatAn p E eP eS eE e₁) n J S).hom
        (rationalSourceSectionMap (psiHatAn p E eP eS eE e₁) n J (zeroRS n)).hom
        (congrArg TopCat.Hom.hom (rationalSourceSectionMap_projection
          (psiHatAn p E eP eS eE e₁) n J S)) z z' :=
  replacedAFSRationalFibreHomologyMap_square R k
    (psiHatAn p E eP eS eE e₁) (galEtGL p (E.ψ⁻¹ : Gal ℂ) e₃)
    (psiHatAn_kapAn p E eP eS eE e₁ e₃) n J S x x' y y' z z'

end StableAdams.RankOneFiberDegree
