module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.LocalizationComparison
import StableAdams.AlgebraicTopology.Quasicategory.Core.JHomotopy
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.CurryEvaluation
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TrivialPathFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.MarkedFun
open StableAdams.SmashingLocalization
open StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

/-- Prescribed central square lifts of the same raw diagram become
walking-isomorphism homotopic in the original localization. -/
theorem nativeCentralAction_lifts_jHomotopy (p : ℕ) {K : SSet.{1}}
    (a b : K ⟶ hcNerve.{0, 1} (NativeCentralUnitSquares p))
    (hraw : a ≫ nativeCentralRawNerve p = b ≫ nativeCentralRawNerve p) :
    let post := DiscreteHc.hcMap (nativeCentralReflected p) ≫ nativeCentralPsi p
    Nonempty (JHomotopy (a ≫ post) (b ≫ post)) := by
  obtain ⟨H, -⟩ := PfProps.jHomotopy_lift (nativeCentralRawNerve p)
    (nativeCentralRawNerve_rlp p) a b hraw
  exact ⟨CTest.JHomotopy.post H _⟩

private abbrev centralLL (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p)

local instance nativeCentralLiftComparisonQuasicategory (p : ℕ) :
    (centralLL p).Quasicategory := LocalizationSourceMap.llQuasicategory (WJp p)

/-- A finite-range core comparison for one chosen square lift transports
to every lift of the same raw action. The new comparison projects to the
exact second endpoint, with no requirement that the lifts agree at a mark. -/
theorem nativeCentralAction_lifts_coreHomotopy (p : ℕ) {K : SSet.{1}}
    (a b : K ⟶ hcNerve.{0, 1} (NativeCentralUnitSquares p))
    (hraw : a ≫ nativeCentralRawNerve p = b ≫ nativeCentralRawNerve p)
    (ac : K ⟶ (core (centralLL p) : SSet.{1}))
    (ha : ac ≫ (core (centralLL p)).ι =
      a ≫ DiscreteHc.hcMap (nativeCentralReflected p) ≫ nativeCentralPsi p) :
    ∃ bc : K ⟶ (core (centralLL p) : SSet.{1}),
      bc ≫ (core (centralLL p)).ι =
        b ≫ DiscreteHc.hcMap (nativeCentralReflected p) ≫ nativeCentralPsi p ∧
      StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic ac bc := by
  let post := DiscreteHc.hcMap (nativeCentralReflected p) ≫ nativeCentralPsi p
  obtain ⟨H⟩ := nativeCentralAction_lifts_jHomotopy p a b hraw
  obtain ⟨e, he⟩ := CTest.eqRel_of_jHomotopy H
  let W : Set (K _⦋1⦌) := Set.univ
  have hm := replete K W (centralLL p) e.edge
    ((isEquivEdge_congr e (SSet.Edge.mk' e.edge) rfl).1 he)
  rw [e.src_eq, e.tgt_eq, ← ha] at hm
  have hmarked : IsMarked K W (centralLL p) (CTest.toV (ac ≫ (core (centralLL p)).ι)) := by
    intro w _
    let : SSet.KanComplex (core (centralLL p) : SSet.{1}) := core_kanComplex
    exact isEquivEdge_of_kan (core (centralLL p)).ι (ac.app (op ⦋1⦌) w)
  let bc : K ⟶ (core (centralLL p) : SSet.{1}) :=
    DerPB.toCore (b ≫ post) (fun w => hm.mp hmarked w (Set.mem_univ _))
  exact ⟨bc, rfl, simpHomotopic_core_of_ambientJHomotopy (ha ▸ H)⟩

open MonoidalCategory CartesianMonoidalCategory SSet RealizationPiZero

end StableAdams.EvenPicardSpectrum.MayRectification
