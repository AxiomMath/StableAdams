module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.ConnectiveKIso
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitJMap
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.CoordinateLiftCategory
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.ULiftWeakEquivalence

@[expose] public section

open CategoryTheory MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

open private integerSS buLocal from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU

/-- The actual signed virtual BU model is Kan, including its universe lift. -/
theorem intTimesLocalBU_kan : SSet.KanComplex (intTimesLocalBU p) := by
  have hBU : SSet.KanComplex (buLocal p) := by
    change SSet.KanComplex (TopCat.toSSet.obj _)
    infer_instance
  have : SSet.KanComplex (integerSS ⊗ buLocal p) :=
    CoherentNerveTrivialFibration.LiftCat.kan_tensor _ _ (CoherentNerveTrivialFibration.LiftCat.cst_kan ℤ) hBU
  exact StableAdams.SectionedFibrationClassification.ULiftW.kan_UL _

open HomotopicalAlgebra SSet.modelCategoryQuillen in
private theorem representative_into_kan {X Y : SSet.{1}} [SSet.KanComplex Y]
    (f : SSetW.weakEquivalences.Q.obj X ⟶ SSetW.weakEquivalences.Q.obj Y) :
    ∃ a : X ⟶ Y, SSetW.weakEquivalences.Q.map a = f := by
  let := KanQuillen.modelCategory.{1}
  have : IsFibrant Y := (isFibrant_iff _).2 inferInstance
  have : IsCofibrant X := by
    rw [isCofibrant_iff]
    exact cofibration_of_mono _
  have : SSetW.weakEquivalences.{1}.Q.IsLocalization (weakEquivalences SSet.{1}) :=
    (inferInstance : SSetW.weakEquivalences.{1}.Q.IsLocalization SSetW.weakEquivalences)
  exact map_surjective_of_isLocalization SSetW.weakEquivalences.Q _ _ f

open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ

/-- The zero space of the specified omega-spectrum replacement of the stable Adams orbit. -/
abbrev placOrbitZeroSpace := zeroSSet.obj (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1})

private abbrev orbitZeroIso := derivedZeroSpaceFacIso.app (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1})

/-- The named inclusion on the concrete zero-space models. -/
abbrev placOrbitZeroInclusion :=
  (kuZeroSpaceIso p).inv ≫
    derivedZeroSpace.map (homotopyOrbitInclusionOfIso (fractureAdamsOperation p q) (paperPlacSource p q hpq)) ≫ (orbitZeroIso p q).hom

/-- The named orbit classifier on the concrete zero-space models. -/
abbrev placOrbitZeroClassifier :=
  (orbitZeroIso p q).inv ≫ derivedZeroSpace.map (homotopyOrbitJ p q hpq) ≫ (evenPicardZeroSpaceIso p).hom

end StableAdams.PLocalStableAdamsConjecture
