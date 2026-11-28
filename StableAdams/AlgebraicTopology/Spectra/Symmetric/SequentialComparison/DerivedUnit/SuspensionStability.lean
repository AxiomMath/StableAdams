module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Desuspension
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LevelQuillenAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystemTransitions
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.CofibrantOfFree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.StablyTrivial
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.FreeShift
import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.FreeSmashCircle
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.FreeZero
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Truncation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The free derived units for `n ≥ 1` and the unit/counit assembly, from suspension stability

* `endIncl_cof`: for a strictly cofibrant `Y`, the end inclusion `Y ⊗ * ⟶ Y ⊗ Δ[1]` is a strict
  cofibration (`pushoutProduct` of `0 ⟶ Y` with the vertex; `0 ⊗ K` has point levels);
* `cone_cof`, **`derivedUnit_cone`**: the cone of a strictly cofibrant `Y` is strictly cofibrant (cobase
  change of `endIncl`), hence has the derived unit (`derivedUnit_of_trivial`, `cone_isZero`);
* `SuspStab`: the named symmetric suspension-stability input — for every strictly cofibrant `Y`, the
  fibre map `kAc Y : V(Y ⊗ *) ⟶ L_B ×_{L_D} *` lies in `W_Ω`. It is a statement about the actual
  model only; it does not mention or assume any derived unit;
* **`derivedUnit_desusp`**: under `SuspStab`, the derived unit at `Σ Y` gives it at `Y` (`derivedUnit_tensor_of_susp`, `tensorUnitIso`, `derivedUnit_of_iso`);
* **`derivedUnit_free_all`**: under `SuspStab`, `DerivedUnit (F̃_n K)` for all `n`, `K` (induction with
  `derivedUnit_susp_free`);
* **`derivedUnit_cofibrant_of_stab`**, **`derivedCounit_of_stab`**: under `SuspStab`, the derived unit at
  every strictly cofibrant sequential spectrum and the derived counit at every `J`-fibrant symmetric
  spectrum (`derivedUnit_of_cofibrant`, `derivedCounit_of_free`).
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Simplicial

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.DesuspAssembly

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.SeqCone StableAdams.ConnectiveComplexKTheory.SymStab.SeqSusp

attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

lemma cof_iff {E F : Spectrum.{0}} (f : E ⟶ F) :
    (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (f : (E : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ F) ↔
      Spectrum.IsStrictCofibration f :=
  ⟨(StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.1 _).1, (StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.1 _).2⟩

/-- **The end inclusion of a strictly cofibrant spectrum is a strict cofibration.** -/
theorem endIncl_cof (Y : Spectrum.{0}) (hY : Spectrum.IsStrictCofibration (initial.to Y)) :
    Spectrum.IsStrictCofibration (endIncl Y) := by
  have h0 := UnitAsm.isStrictCofibration_fromZero_of_initial Y hY
  let sq := Functor.PushoutObjObj.ofHasPushout StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial.tensorBif
    (Spectrum.fromZero Y) (StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.vtx 1)
  have hι := (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial.pushoutProduct (Spectrum.fromZero Y) h0
    (StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.vtx 1) sq).1
  have hg : IsIso ((StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial.tensorBif.obj (Spectrum.zero : Spectrum.{0})).map
      (StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.vtx 1)) :=
    StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.isIso_of_level _ fun n => StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.isIso_of_subsingleton _
      (fun k => StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.smash_pt_subsingleton _ k) (fun k => StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.smash_pt_subsingleton _ k)
  have hinl : IsIso sq.inl :=
    (MorphismProperty.isomorphisms _).of_isPushout sq.isPushout hg
  have e : endIncl Y = sq.inl ≫ sq.ι := sq.inl_ι.symm
  obtain ⟨inv, h1, h2⟩ := hinl.out
  have hiso : IsIso (C := StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (sq.inl : ((Y.tensor (𝟙_ SSet.{0}) : Spectrum.{0}) :
      StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (sq.pt : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := ⟨⟨inv, h1, h2⟩⟩
  have hc1 : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (sq.inl : ((Y.tensor (𝟙_ SSet.{0}) : Spectrum.{0}) :
      StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (sq.pt : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) :=
    (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}).of_isIso _
  have hc2 : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (sq.ι : (sq.pt : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶
      ((Y.tensor Δ[1] : Spectrum.{0}) : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := (cof_iff _).2 hι
  rw [e]
  exact (cof_iff _).1 ((cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}).comp_mem _ _ hc1 hc2)

/-- **The cone of a strictly cofibrant spectrum is strictly cofibrant.** -/
theorem cone_cof (Y : Spectrum.{0}) (hY : Spectrum.IsStrictCofibration (initial.to Y)) :
    Spectrum.IsStrictCofibration (initial.to (cone Y)) := by
  apply Trunc.isStrictCofibration_initial_of_fromZero
  have h : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (pushout.inl (toZ Y) (endIncl Y) :
      ((Spectrum.zero : Spectrum.{0}) : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (cone Y : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) :=
    (cofibrations _).of_isPushout (cone_isPushout Y) ((cof_iff _).2 (endIncl_cof Y hY))
  have he : Spectrum.fromZero (cone Y) = pushout.inl (toZ Y) (endIncl Y) := Spectrum.isInitialZero.hom_ext _ _
  rw [he]
  exact (cof_iff _).1 h

/-- **The derived unit at the cone.** -/
theorem derivedUnit_cone (Y : Spectrum.{0}) (hY : Spectrum.IsStrictCofibration (initial.to Y)) :
    UnitAsm.DerivedUnit (cone Y) :=
  DerivedUnitTrivial.derivedUnit_of_trivial (cone_cof Y hY) (cone_isZero Y)

/-- **Symmetric suspension stability** (named input): the fibre map `UnitDesusp.kAc Y` is a stable equivalence. -/
def SuspStab : Prop :=
  ∀ Y : Spectrum.{0}, Spectrum.IsStrictCofibration (initial.to Y) → WOmega (UnitDesusp.kAc Y)

variable (hS : SuspStab)
include hS

/-- **Desuspension of the derived unit.** -/
theorem derivedUnit_desusp (Y : Spectrum.{0}) (hY : Spectrum.IsStrictCofibration (initial.to Y))
    (hSig : UnitAsm.DerivedUnit (susp Y)) : UnitAsm.DerivedUnit Y :=
  FreeSmashC.derivedUnit_of_iso (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial.tensorUnitIso Y).symm
    (UnitDesusp.derivedUnit_tensor_of_susp Y (derivedUnit_cone Y hY) hSig (hS Y hY))

/-- **All free derived units.** -/
theorem derivedUnit_free_all (n : ℕ) (K : PtSSet.{0}) : UnitAsm.DerivedUnit ((seqFreeSpectrum n).obj K) := by
  induction n generalizing K with
  | zero => exact FreeZeroUnit.derivedUnit_freeZero K
  | succ n ih =>
    have h := derivedUnit_desusp hS _ (FreeShift.free_cof (1 + n) K)
      (FreeSmashC.derivedUnit_susp_free n K (ih K))
    rwa [Nat.add_comm 1 n] at h

/-- **The derived unit at every strictly cofibrant sequential spectrum.** -/
theorem derivedUnit_cofibrant_of_stab {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X)) :
    UnitAsm.DerivedUnit X :=
  UnitAsm.derivedUnit_of_cofibrant (derivedUnit_free_all hS) hX

/-- **The derived counit at every `J`-fibrant symmetric spectrum.** -/
theorem derivedCounit_of_stab {E : SymmetricSpectrum} (hE : J.rlp (terminal.from E)) {X : Spectrum.{0}}
    (q : X ⟶ forgetSeq.obj E) (hX : Spectrum.IsStrictCofibration (initial.to X))
    (hq : seqLevelT q) : WOmega ((forgetSeqAdj.homEquiv _ _).symm q) :=
  UnitAsm.derivedCounit_of_free (derivedUnit_free_all hS) hE q hX hq

end StableAdams.ConnectiveComplexKTheory.SymStab.DesuspAssembly
