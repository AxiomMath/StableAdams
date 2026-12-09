module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionGradeFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

universe u

def zeroSectionFiberIso {G : GradedGamma.{u}} (X : RigS G) (n : ℕ) (I : Vec n) :
    (X.sec n I).obj (zeroRS n) ≅ X.zeroGraded.fiber n I := by
  letI : ∀ K, IsIso ((zeroSectionFiberIncl X n I).app K) := fun K =>
    (ConcreteCategory.isIso_iff_bijective _).2 (zeroSectionFiberIncl_bijective X n I K)
  letI : IsIso (zeroSectionFiberIncl X n I) := NatIso.isIso_of_isIso_app _
  exact asIso (zeroSectionFiberIncl X n I)

theorem zeroSectionFiberIso_hom {G : GradedGamma.{u}} (X : RigS G) (n : ℕ) (I : Vec n) :
    (zeroSectionFiberIso X n I).hom = zeroSectionFiberIncl X n I := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero

open AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.SegalSphereSpectrum
open DerivedKappa

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "R" => Constr.RF.obj (AFS.afsObj (kapAn p E eP eS eE e₁ e₃))
local notation "ψ" => Constr.RF.map (psiAFSTop p E eP eS eE e₁ e₃)

def rankOneZeroSectionIso :
    ((R).X.sec 1 rankOne).obj (zeroRS 1) ≅ X₁ p E eP eS eE e₁ e₃ :=
  zeroSectionFiberIso (R).X 1 rankOne

theorem rankOneZeroSectionIso_adams :
    (show RigSHom (R).X (R).X from ψ).φ 1 rankOne (zeroRS 1) ≫
        (rankOneZeroSectionIso p E eP eS eE e₁ e₃).hom =
      (rankOneZeroSectionIso p E eP eS eE e₁ e₃).hom ≫ f₁ p E eP eS eE e₁ e₃ :=
  zeroSectionFiberIncl_natural (R).X 1 rankOne (show RigSHom (R).X (R).X from ψ)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
