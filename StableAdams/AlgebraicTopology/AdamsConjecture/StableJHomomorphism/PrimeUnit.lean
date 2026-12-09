module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.FundamentalGroupUnits
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.PLocalAdamsHomotopyAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable {p : ℕ} [Fact p.Prime]

theorem coprime_of_prime_ne {q : ℕ} [Fact q.Prime] (hpq : p ≠ q) : Nat.Coprime q p :=
  (Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).2 hpq.symm

variable (p) in
def primeLocalUnit (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable.qUnit p q Fact.out (coprime_of_prime_ne hpq)

theorem primeLocalUnit_coe (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) :
    ((primeLocalUnit p q hpq : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) = (q : StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
  StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable.qUnit_coe p q Fact.out (coprime_of_prime_ne hpq)

theorem targetQReadout_eq_primeLocalUnit_iff (y : (targetZero p) _⦋0⦌) {uU : UnitMark p}
    (hU : InvertibleComponents.Unit
      (qP (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)) uU)
    (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y = (coreToZero p).app _ (unitCoreVertex uU))
    (s : (Core.LMap y y) _⦋0⦌) (σ : (Core.LMap (unitCoreVertex uU) (unitCoreVertex uU)) _⦋0⦌)
    (hs : vertexCast h (edgeLoop _ (pushLoop (StableAdams.EvenPicardSpectrum.projectionZero p) y s)) =
      edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex uU) σ))
    (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) :
    targetQReadout y hU h (edgeLoop y s) = primeLocalUnit p q hpq ↔
      (StableAdams.PicardCoreUnitCoordinate.origUnitLoopCoord p hU (SSet.π₀.mk σ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) = q := by
  rw [targetQReadout_positive_edge y hU h s σ hs, Units.ext_iff, primeLocalUnit_coe]

end StableAdams.PLocalStableAdamsConjecture
