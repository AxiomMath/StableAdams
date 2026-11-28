module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.RigidReedyU

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

private abbrev locSF (p : ℕ) [Fact p.Prime] : SSet.{u} ⥤ SSet.{u} :=
  SR ⋙ pUFunctor p

def plObjMapExact (p : ℕ) [Fact p.Prime] {A B : RigSObj.{u}} (f : A ⟶ B) :
    componentwisePLocalization p A ⟶ componentwisePLocalization p B :=
  (show RigSHom (componentwisePLocalization p A).X (componentwisePLocalization p B).X from
    PtDiag.homOf (D := plD p A) (D' := plD p B)
      (Functor.whiskerRight (PsiMap f) (locSF p)))

theorem plObjMapExact_section (p : ℕ) [Fact p.Prime] {A B : RigSObj.{u}} (f : A ⟶ B)
    (n : ℕ) (I : Vec n) (S : RS n) :
    (show RigSHom _ _ from plObjMapExact p f).φ n I S =
      (locSF p).map ((show RigSHom A.X B.X from f).φ n I S) :=
  congrArg (fun a : (A.X.sec n I).obj S ⟶ (B.X.sec n I).obj S => (locSF p).map a)
    (PsiMap_app f ⟨n, I, S⟩)

theorem plObjMapExact_isEquiv (p : ℕ) [Fact p.Prime] {A B : RigSObj.{u}} (f : A ⟶ B)
    (hf : RigSObj.IsEquiv f) : RigSObj.IsEquiv (plObjMapExact p f) := by
  intro n I S
  rw [plObjMapExact_section]
  exact weq_pU_map p _ (weq_SR_map _ (hf n I S))

def plObjZeroMapExact (p : ℕ) [Fact p.Prime] {A B : RigSObj.{u}} (f : A ⟶ B) :
    GradedHom (componentwisePLocalization p A).X.zeroGraded (componentwisePLocalization p B).X.zeroGraded :=
  RigSHom.zeroNatGraded (show RigSHom _ _ from plObjMapExact p f)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
