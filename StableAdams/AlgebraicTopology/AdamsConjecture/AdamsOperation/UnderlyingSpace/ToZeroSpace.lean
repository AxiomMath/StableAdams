module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.PicardComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

open private zeroCoefficientTargetInclusion_val
  from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation

/-- A rigid map commutes with the actual inclusion of each zero-support grade. -/
theorem zeroCoefficientTargetInclusion_rigHom {A B : RigSObj.{1}} (f : A ⟶ B) (grade : Vec 1) :
    (show RigSHom A.X B.X from f).φ 1 grade (zeroRS 1) ≫ zeroCoefficientTargetInclusion B 1 grade =
      zeroCoefficientTargetInclusion A 1 grade ≫
        PtSSet.toSSet.map ((RigSHom.zeroNat (show RigSHom A.X B.X from f)).hom.app (FinPt.of 1)) := by
  let h : RigSHom A.X B.X := f
  refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
  change ((zeroCoefficientTargetInclusion B 1 grade).app K ((h.φ 1 grade (zeroRS 1)).app K x)).val =
    ((h.base.f.hom.app (FinPt.of 1)).app K).toFun
      ((zeroCoefficientTargetInclusion A 1 grade).app K x).val
  rw [zeroCoefficientTargetInclusion_val, zeroCoefficientTargetInclusion_val]
  exact congrArg Subtype.val (RigS.appEq (h.φ_emb 1 grade (zeroRS 1)) K x)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev markedFracture :=
  arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

private abbrev markedRFMap : RF.obj (markedFracture p q) ⟶ RF.obj (markedFracture p q) :=
  RF.map (psiAFSTop p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))

/-- The actual restriction of the marked Adams map to the selected unary zero-section grade. -/
abbrev placMarkedUnaryZeroAdams (grade : Vec 1) :=
  (show RigSHom (RF.obj (markedFracture p q)).X (RF.obj (markedFracture p q)).X
    from markedRFMap p q).φ 1 grade (zeroRS 1)

/-- The actual inclusion of the zero-support unary grade followed by the Segal unit. -/
def placMarkedUnaryZero_toQZero (grade : Vec 1) :=
  zeroCoefficientTargetInclusion (RF.obj (markedFracture p q)) 1 grade ≫
    PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp (reedyZeroSection (markedFracture p q)))

/-- Before localization, the entrance strictly intertwines the grade restriction
and level zero of the specified spectrum replacement of the actual Adams map. -/
theorem placMarkedUnaryZero_toQZero_adams (grade : Vec 1) :
    placMarkedUnaryZeroAdams p q grade ≫ placMarkedUnaryZero_toQZero p q grade =
      placMarkedUnaryZero_toQZero p q grade ≫
        PtSSet.toSSet.map ((Spectrum.qFunctor.map (fractureAdamsOperation p q)).f 0) := by
  let f := rfZeroMap (psiAFSTop p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
  unfold placMarkedUnaryZero_toQZero
  rw [← Category.assoc, zeroCoefficientTargetInclusion_rigHom, Category.assoc,
    ← Functor.map_comp]
  change _ ≫ PtSSet.toSSet.map (f.hom.app (FinPt.of 1) ≫ _) = _
  rw [SegalGroupCompletionComparison.srcCmp_natural f, Functor.map_comp, ← Category.assoc]
  rfl

/-- The zero-support unary entrance viewed in the derived zero space. -/
def placMarkedUnaryZero_toDerivedZero (grade : Vec 1) :=
  SSetW.weakEquivalences.{1}.Q.map
    (zeroCoefficientTargetInclusion (RF.obj (markedFracture p q)) 1 grade) ≫
    placSegalZeroUnit (reedyZeroSection (markedFracture p q))

/-- The derived entrance commutes with the actual selected stable Adams endomorphism. -/
theorem placMarkedUnaryZero_toDerivedZero_adams (grade : Vec 1) :
    SSetW.weakEquivalences.{1}.Q.map (placMarkedUnaryZeroAdams p q grade) ≫
        placMarkedUnaryZero_toDerivedZero p q grade =
      placMarkedUnaryZero_toDerivedZero p q grade ≫
        derivedZeroSpace.map (Ho.map (fractureAdamsOperation p q)) := by
  let f := rfZeroMap (psiAFSTop p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
  unfold placMarkedUnaryZero_toDerivedZero
  rw [← Category.assoc, ← Functor.map_comp, zeroCoefficientTargetInclusion_rigHom,
    Functor.map_comp, Category.assoc]
  change _ ≫ (SSetW.weakEquivalences.{1}.Q.map (PtSSet.toSSet.map (f.hom.app (FinPt.of 1))) ≫ _) = _
  rw [placSegalZeroUnit_natural f, ← Category.assoc]
  rfl

end StableAdams.PLocalStableAdamsConjecture
