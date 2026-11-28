module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.OfUnderlyingSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.EvenHomotopyPower
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ArithmeticFractureSquare.Serre StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

private abbrev markedSpectrum (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :=
  (reedyZeroSection (arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
    (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))).nabla

/-- In degree 2(n+1), the single unary rank n+1 suffices to determine the marked stable coefficient. -/
theorem placMarkedAdams_stablePiEven_of_unaryPower (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (n : ℕ)
    (h : let J := StableAdams.AlgebraicPermutativeCategories.RankLocal.vecOne (n + 1)
      let f := (SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom
      ∀ x (δ : Path (f x) x) (v : HomotopyGroup (Fin (2 * n + 2)) _ x),
        basepointChange δ (2 * n + 2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ (q ^ (n + 1)))
    (y : (markedSpectrum p q).stableHomotopyGroup (((2 * n : ℕ) : ℤ) + 2)) :
    stableHomotopyGroupMap (fractureAdamsOperation p q) (((2 * n : ℕ) : ℤ) + 2) y = (q ^ (n + 1)) • y :=
  placMarkedAdams_stablePow_of_unary p q hpq (n + 1) (2 * n) (q ^ (n + 1)) (by omega) h y

/-- In every positive even degree, the actual marked stable Adams map acts by the classical scalar. -/
theorem placMarkedAdams_stablePiEven (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (k : ℕ)
    (y : (markedSpectrum p q).stableHomotopyGroup (((2 * k : ℕ) : ℤ) + 2)) :
    stableHomotopyGroupMap (fractureAdamsOperation p q) (((2 * k : ℕ) : ℤ) + 2) y = (q ^ (k + 1)) • y :=
  placMarkedAdams_stablePiEven_of_unaryPower p q hpq k
    (placMarkedUnaryZeroAdams_piEven_power p q hpq (StableAdams.AlgebraicPermutativeCategories.RankLocal.vecOne (k + 1))
      k (Nat.le_refl _)) y

end StableAdams.PLocalStableAdamsConjecture
