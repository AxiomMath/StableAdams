module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.OnePointEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.FrameEdge
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (J : Vec 1)

private abbrev P := selfEqFixedSmash X
private abbrev Q := selfEqDiscreteFixedSmash X
private abbrev S := zeroRS 1

variable (g : GK (rankOneFactors X J))

def mayF4RigidArrow : (rigidK (P X) (mayGrade J) S).Mor :=
  (rigidMorHomeo₂ (P X) (mayGrade J) S).symm
    ((ptVS (P X) (mayGrade J) S, 1), frameLabel X J g)

theorem mayF4RigidArrow_forward :
    (WS (P X) (mayGrade J) S).morMap (mayF4RigidArrow X J g) = forwardFrameArrow X J g := rfl

def mayF4ProjectedRigidArrow : (rigidK (Q X) (mayGrade J) S).Mor :=
  (pushRigidKE (selfEqProj X) (mayGrade J) S).morMap (mayF4RigidArrow X J g)

/-- The retained directed F4 arrow with its inverse-pair endpoint data, on the original unary tag. -/
def mayF4UnaryArrow : (mayUnaryCategory X).Mor :=
  (mayF4ProjectedRigidArrow X J g).1.1

def mayF4BarEdge : (mayOperatorBar X) _⦋1⦌ :=
  nativeMayUnaryBarEdge X (mayF4UnaryArrow X J g)

theorem mayF4BarParamArrow (t : simplexParameter 1) :
    mayOperatorBarParamArrow X (mayF4BarEdge X J g) 1 0 1 (by decide) t = mayF4UnaryArrow X J g :=
  nativeMayUnaryBarParamArrow X (mayF4UnaryArrow X J g) t

private def rigidArrowSimplex {C : KArrowCat.{1}} (e : C.Mor) : C.singNerve _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (C.internalNerve.obj (op ⦋1⦌)) (op ⦋1⦌)).symm
    (ContinuousMap.const _ (ComposableArrows.mk₁
      (⟨e, rfl, rfl⟩ : (C.src e : C.Obj) ⟶ (C.tgt e : C.Obj))))

def mayF4RigidSimplex : (rigSecE (P X) 1 J).obj S _⦋1⦌ :=
  rigidArrowSimplex (mayF4RigidArrow X J g)

theorem mayF4ProjectedRigidArrow_section :
    ((rigHomKE (selfEqProj X)).φ 1 J S).app (op ⦋1⦌) (mayF4RigidSimplex X J g) =
      rigidArrowSimplex (mayF4ProjectedRigidArrow X J g) := by
  let F := pushRigidKE (selfEqProj X) (mayGrade J) S
  let D := rigidK (Q X) (mayGrade J) S
  let e := mayF4RigidArrow X J g
  apply (TopCat.toSSetObjEquiv _ (op ⦋1⦌)).injective
  change (F.nerveMap.app (op ⦋1⦌)).hom.comp
      (TopCat.toSSetObjEquiv _ _ (rigidArrowSimplex e)) =
    TopCat.toSSetObjEquiv _ _ (rigidArrowSimplex (F.morMap e))
  simp only [rigidArrowSimplex]
  apply ContinuousMap.ext
  intro t
  change F.levelMap 1 (ComposableArrows.mk₁ _) = ComposableArrows.mk₁ _
  apply ComposableArrows.ext₁ (F.src_morMap e).symm (F.tgt_morMap e).symm
  apply ArrowCat.hom_ext
  exact (ArrowCat.eqToHom_comp_comp_eqToHom_val (F.src_morMap e).symm
    (⟨F.morMap e, rfl, rfl⟩ : (D.src (F.morMap e) : D.Obj) ⟶ (D.tgt (F.morMap e) : D.Obj))
    (F.tgt_morMap e)).symm

end StableAdams.EvenPicardSpectrum.MayRectification
