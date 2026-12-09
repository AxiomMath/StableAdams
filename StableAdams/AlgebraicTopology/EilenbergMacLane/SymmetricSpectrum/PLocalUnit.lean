module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PLocalFibrant
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.UnitComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SmashingLocalization

def localTargetFactor (p : ℕ) {E Z : SymmetricSpectrum}
    (hZ : (Jp p).rlp (terminal.from Z)) (u : E ⟶ Z) :
    {f : Lc p E ⟶ Z // centralUnit p E ≫ f = u} := by
  letI := StableAdams.ConnectiveComplexKTheory.SymStab.centralModelStructure p
  have : Fibration (terminal.from Z) := (fibration_iff _).2 hZ
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).1 (central_unit_reflection p E).1
  let sq : CommSq u (centralUnit p E) (terminal.from Z) (terminal.from (Lc p E)) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

variable (p : ℕ) [Fact p.Prime]

def localizedCoefficientUnit :
    Rp p ⟶ coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
  (localTargetFactor p (localCoefficient_jpFibrant p)
    (MonObj.one (X := coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p)))).val

theorem localizedCoefficientUnit_fac :
    centralUnit p (𝟙_ SymmetricSpectrum) ≫ localizedCoefficientUnit p =
      MonObj.one (X := coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p)) :=
  (localTargetFactor p (localCoefficient_jpFibrant p)
    (MonObj.one (X := coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p)))).property

theorem localizedCoefficientUnit_on_integral
    (x : (piSeq 0).obj (𝟙_ SymmetricSpectrum)) :
    coefficientPiZeroNormalized (StableAdams.ArithmeticFractureSquare.PLocal.R p)
      (((piSeq 0).map (localizedCoefficientUnit p)).hom
        (((piSeq 0).map (centralUnit p (𝟙_ SymmetricSpectrum))).hom x)) =
      (StableAdams.SegalSphereSpectrum.SphereCells.symSpherePiZeroEquiv x :
        StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
  have h := congrArg (fun f ↦ ((piSeq 0).map f).hom x) (localizedCoefficientUnit_fac p)
  rw [Functor.map_comp] at h
  change coefficientPiZeroNormalized _ _ = _
  change (((piSeq 0).map (localizedCoefficientUnit p)).hom
      (((piSeq 0).map (centralUnit p (𝟙_ SymmetricSpectrum))).hom x)) = _ at h
  rw [h]
  exact coefficientPiZeroNormalized_unit _ x

end StableAdams.EilenbergMacLaneRingSpectrum
