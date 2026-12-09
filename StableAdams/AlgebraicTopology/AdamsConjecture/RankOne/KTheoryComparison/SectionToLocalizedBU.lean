module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.ZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.WeakEquivalenceLocalization
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten
open StableAdams.EtaleHomotopyType StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.SequentialDerivedCoequalizer StableAdams.SectionedFibrationClassification.CBar
open StableAdams.RankOneFiberDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
namespace StableAdams.PLocalStableAdamsConjecture
open private markedFracture from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
private abbrev sourceComparison := Ho.obj ((reedyZeroSection (markedFracture p q)).nabla : Spectrum.{1}) ≅
  Ho.obj ((reedyZeroSection (PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex))).nabla : Spectrum.{1})
variable (e : sourceComparison p q)
variable (J : Vec 1)

/-- The actual unary zero-support entrance transported to localized virtual BU. -/
def placMarkedUnary_toLocalBU :=
  placMarkedUnaryZero_toDerivedZero p q J ≫ derivedZeroSpace.map (fractureToKuIsoOfRow p q e).hom ≫ (kuZeroSpaceIso p).hom

theorem placMarkedUnary_toLocalBU_adams :
    toHo.map (placMarkedUnaryZeroAdams p q J) ≫ placMarkedUnary_toLocalBU p q e J =
      placMarkedUnary_toLocalBU p q e J ≫ placLocalBUAdams p q e := by
  have hs := congrArg derivedZeroSpace.map (hoConjugate_square (fractureAdamsOperation p q) (fractureToKuIsoOfRow p q e))
  simp only [Functor.map_comp] at hs
  simp only [placMarkedUnary_toLocalBU, placLocalBUAdams, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, placMarkedUnaryZero_toDerivedZero_adams, Category.assoc,
    ← Category.assoc (derivedZeroSpace.map (Ho.map (fractureAdamsOperation p q))), ← hs, Category.assoc]

end StableAdams.PLocalStableAdamsConjecture
