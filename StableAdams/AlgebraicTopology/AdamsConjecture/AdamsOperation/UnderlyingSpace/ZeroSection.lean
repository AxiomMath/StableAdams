module

public import Mathlib.Data.Nat.Notation
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture

private abbrev zeroMap {A B : RigSObj.{1}} (h : A ⟶ B) (n : ℕ) (I : Vec n) :=
  (show RigSHom A.X B.X from h).φ n I (zeroRS n)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
private abbrev M := arithmeticFractureBGL p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
private abbrev adams := RF.map (psiAFSTop p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))

end StableAdams.PLocalStableAdamsConjecture
