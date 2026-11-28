module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SequentialColimit
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LevelQuillenAdjunction
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Counit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From free derived units to all cofibrant units and to the derived counit of `V ⊣ U`

* `seqLevelT_of_trivialFibration`: strict-model trivial fibrations (`StrictSequentialSpectrumModel.strictModel`) are
  sequential level trivial fibrations;
* `cofibrantReplacement_exists`: every sequential spectrum `Y` has a strictly cofibrant `X` with a
  sequential level trivial fibration `X ⟶ Y` (`strictFact₁`);
* `isStrictCofibration_fromZero_of_initial`: the converse of `isStrictCofibration_initial_of_fromZero`;
* **`derivedUnit_of_cofibrant`**: if the derived unit holds at every free `F̃_n K`, it holds at every
  strictly cofibrant sequential spectrum;
* **`derivedCounit_WOmega`**: for a `J`-fibrant symmetric `E` and a level trivial fibration `q : X ⟶ U E`
  with the derived unit at `X`, the actual derived counit `(homEquiv).symm q : V X ⟶ E` lies in `W_Ω`;
* **`derivedCounit_of_free`**: if the derived unit holds at every free `F̃_n K`, the derived counit at
  every `J`-fibrant `E` and every strictly cofibrant level-trivial replacement of `U E` lies in `W_Ω`, and
  such a replacement exists.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab.UnitAsm

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

section Strict

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictModel

/-- Strict-model trivial fibrations are sequential level trivial fibrations. -/
theorem seqLevelT_of_trivialFibration {E F : Spectrum.{0}} (q : E ⟶ F)
    (h : trivialFibrations Spectrum.{0} q) : seqLevelT q := fun n =>
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.trivialFibrations_le_rlp_I StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts _
    ((StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.trivFib_iff q).1 h n)

/-- **Strictly cofibrant level-trivial replacements exist.** -/
theorem cofibrantReplacement_exists (Y : Spectrum.{0}) :
    ∃ (X : Spectrum.{0}) (q : X ⟶ Y), Spectrum.IsStrictCofibration (initial.to X) ∧ seqLevelT q := by
  let F := StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictFact₁.factorizationData (initial.to Y)
  refine ⟨F.Z, F.p, ?_, seqLevelT_of_trivialFibration _ F.hp⟩
  have e : initial.to F.Z = F.i := initial.hom_ext _ _
  rw [e]
  exact F.hi

end Strict

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

/-- Strict cofibrancy of `⊥ ⟶ E` gives strict cofibrancy of `0 ⟶ E`. -/
theorem isStrictCofibration_fromZero_of_initial (E : Spectrum.{0})
    (h : Spectrum.IsStrictCofibration (initial.to E)) : Spectrum.IsStrictCofibration (Spectrum.fromZero E) := by
  let e : ⊥_ Spectrum.{0} ≅ Spectrum.zero := initialIsoIsInitial Spectrum.isInitialZero
  have he : Spectrum.fromZero E = e.inv ≫ initial.to E := Spectrum.isInitialZero.hom_ext _ _
  have h1 : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (e.inv ≫ initial.to E :
      (Spectrum.zero : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (E : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := by
    refine (cofibrations _).comp_mem _ _ ?_ ((StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.1 _).2 h)
    have hiso : IsIso (C := StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (e.inv : (Spectrum.zero : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶
        (⊥_ Spectrum.{0} : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := ⟨⟨e.hom, e.inv_hom_id, e.hom_inv_id⟩⟩
    exact (cofibrations _).of_isIso _
  rw [he]
  exact (StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.1 _).1 h1

/-- **Free derived units give the derived unit at every strictly cofibrant sequential spectrum.** -/
theorem derivedUnit_of_cofibrant (hfree : ∀ (n : ℕ) (K : PtSSet.{0}), DerivedUnit ((seqFreeSpectrum n).obj K))
    {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X)) : DerivedUnit X :=
  derivedUnit_of_free X (isStrictCofibration_fromZero_of_initial X hX) fun n => hfree n (X.E n)

/-- **The derived counit at `E` is in `W_Ω` once the derived unit holds at the replacement `X`.** -/
theorem derivedCounit_WOmega {E : SymmetricSpectrum} (hE : J.rlp (terminal.from E))
    {X : Spectrum.{0}} (q : X ⟶ forgetSeq.obj E) (hq : seqLevelT q) (hX : DerivedUnit X) :
    WOmega ((forgetSeqAdj.homEquiv _ _).symm q) := by
  have hkW : WOmega (jRepη.app (forgetSeqLeft.obj X)) := llp_rlp_genJ_le_WOmega _ (jRepη_llp _)
  obtain ⟨ε', hε⟩ := counit_extension_exists hE q (jRepη.app (forgetSeqLeft.obj X)) (jRepη_llp _)
  exact derivedCounit_WOmega_of_unit hE q hq (jRep_rlp _) _ hkW ε' hε
    ((derivedUnit_iff X (jRep_rlp _) _ hkW).1 hX)

/-- **Free derived units give the derived counit at every `J`-fibrant symmetric spectrum**, for every
strictly cofibrant level-trivial replacement of `U E` (one exists, `cofibrantReplacement_exists`). -/
theorem derivedCounit_of_free (hfree : ∀ (n : ℕ) (K : PtSSet.{0}), DerivedUnit ((seqFreeSpectrum n).obj K))
    {E : SymmetricSpectrum} (hE : J.rlp (terminal.from E)) {X : Spectrum.{0}} (q : X ⟶ forgetSeq.obj E)
    (hX : Spectrum.IsStrictCofibration (initial.to X)) (hq : seqLevelT q) :
    WOmega ((forgetSeqAdj.homEquiv _ _).symm q) :=
  derivedCounit_WOmega hE q hq (derivedUnit_of_cofibrant hfree hX)

end StableAdams.ConnectiveComplexKTheory.SymStab.UnitAsm
