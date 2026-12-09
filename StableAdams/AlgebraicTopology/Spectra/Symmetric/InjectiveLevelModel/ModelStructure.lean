module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.Generators
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.CountableLifting
import StableAdams.CategoryTheory.MorphismProperty.LlpInverseImage
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The injective level model structure on symmetric spectra

Model: `SymmetricSpectrum =
Mod SymmetricSequence.{0} sphere` (adapted from Tau Ceti), universe zero.

`injLevelModel : ModelCategory SymmetricSpectrum` (a `def`): cofibrations are the level
monomorphisms (`levelMono`), weak equivalences the level weak equivalences (`levelW`), fibrations
the maps lifting against level trivial monomorphisms (`injFib = (levelMono ⊓ levelW).rlp`).

* `injI_cof_levelMono`, `injJ_cof_levelTrivMono`: `𝓘`- and `𝓙`-cofibrations are level (trivial)
  monomorphisms (colimit preservation of the levels).
* `levelMono_rlp_le_levelT`: maps lifting against all level monomorphisms are level trivial
  fibrations (they lift against the projective generators `F_n(∂Δ[m]₊ → Δ[m]₊)`, which are level
  monomorphisms), hence level weak.
* `injTrivFib_iff`: `injFib ⊓ levelW = levelMono.rlp = injI.rlp` (retract argument).
* Functorial factorizations from the small object argument for `𝓘`, `𝓙`, and the lifting
  theorems `levelMono_rlp_of_injI`, `levelTrivMono_rlp_of_injJ`.
* `inj_isCofibrant`: every spectrum is cofibrant.
* `injLevel_replacement`: every spectrum embeds level weakly into an injective-fibrant spectrum.
-/

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory Opposite

namespace StableAdams.SectionedFibrationClassification.SymSp.Inj

noncomputable section

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp ProjLevel

/-! ### Cofibrations of the generators -/

lemma injI_le_inv (n : ℕ) :
    injI ≤ (MorphismProperty.llp (ptLift I.rlp)).inverseImage (evSpectrum n) := by
  intro _ _ f hf
  rw [MorphismProperty.inverseImage_iff, llp_ptLift_iff, KanQuillen.llp_rlp_I]
  exact injI_le f hf n

lemma injJ_le_inv (n : ℕ) :
    injJ ≤ (MorphismProperty.llp (ptLift J.rlp)).inverseImage (evSpectrum n) := by
  intro _ _ f hf
  rw [MorphismProperty.inverseImage_iff, llp_ptLift_iff]
  have h := injJ_le f hf
  exact KanQuillen.trivialCofibrations_le_anodyne KanQuillen.keyFacts _ ⟨h.1 n, h.2 n⟩

/-- **`𝓘`-cofibrations are level monomorphisms.** -/
theorem injI_cof_levelMono : injI.rlp.llp ≤ levelMono := by
  intro _ _ f hf n
  have := LlpInv.llp_rlp_le.{0} (evSpectrum n) (ptLift I.rlp) injI (injI_le_inv n) _ hf
  change MorphismProperty.llp (ptLift I.rlp) ((evSpectrum n).map f) at this
  rw [llp_ptLift_iff, KanQuillen.llp_rlp_I] at this
  exact this

/-- **`𝓙`-cofibrations are level trivial monomorphisms.** -/
theorem injJ_cof_levelTrivMono : injJ.rlp.llp ≤ levelTrivMono := by
  intro _ _ f hf
  have ha : ∀ n, anodyneExtensions (lev n f) := fun n => by
    have := LlpInv.llp_rlp_le.{0} (evSpectrum n) (ptLift J.rlp) injJ (injJ_le_inv n) _ hf
    change MorphismProperty.llp (ptLift J.rlp) ((evSpectrum n).map f) at this
    rw [llp_ptLift_iff] at this
    exact this
  refine ⟨fun n => ?_, fun n => KanQuillen.anodyneExtensions_le_weakEquivalences _ (ha n)⟩
  have h : I.rlp.llp (lev n f) := antitone_llp KanQuillen.rlp_I_le_rlp_J _ (ha n)
  rw [KanQuillen.llp_rlp_I] at h
  exact h

/-! ### Trivial fibrations -/

lemma genI_le_levelMono : genI ≤ levelMono := fun _ _ f hf =>
  genI_cof_levelMono f (le_llp_rlp genI f hf)

/-- **Maps lifting against all level monomorphisms are level trivial fibrations.** -/
theorem levelMono_rlp_le_levelT : levelMono.rlp ≤ levelT := fun _ _ p hp =>
  (rlp_genI_iff p).1 (antitone_rlp genI_le_levelMono p hp)

lemma levelMono_rlp_le_levelW : levelMono.rlp ≤ levelW := fun _ _ p hp =>
  ((levelF_levelW_iff p).2 (levelMono_rlp_le_levelT p hp)).2

lemma levelTrivMono_le_levelMono : levelTrivMono ≤ levelMono := fun _ _ _ h => h.1

lemma levelMono_rlp_le_injFib : levelMono.rlp ≤ injFib :=
  antitone_rlp levelTrivMono_le_levelMono

theorem injI_rlp_eq : injI.rlp = levelMono.rlp :=
  le_antisymm (fun _ _ p hp => levelMono_rlp_of_injI p hp) (antitone_rlp injI_le)

/-- **Injective trivial fibrations**: `injFib ⊓ levelW = levelMono.rlp`. -/
theorem injTrivFib_iff {X Y : SymmetricSpectrum} (p : X ⟶ Y) :
    (injFib p ∧ levelW p) ↔ levelMono.rlp p := by
  refine ⟨fun ⟨hf, hw⟩ => ?_, fun h => ⟨levelMono_rlp_le_injFib p h, levelMono_rlp_le_levelW p h⟩⟩
  let h := factorizationData injI.rlp.llp injI.rlp p
  have hq : levelMono.rlp h.p := injI_rlp_eq ▸ h.hp
  have hiw : levelW h.i :=
    levelW.of_postcomp _ _ (levelMono_rlp_le_levelW _ hq) (by rw [h.fac]; exact hw)
  have : HasLiftingProperty h.i p := hf _ ⟨injI_cof_levelMono _ h.hi, hiw⟩
  exact levelMono.rlp.of_retract (RetractArrow.ofRightLiftingProperty h.fac) hq

/-- **Level monomorphisms are the `𝓘`-cofibrations.** -/
theorem levelMono_eq : levelMono = injI.rlp.llp :=
  le_antisymm (fun _ _ i hi _ _ p hp => levelMono_rlp_of_injI p hp _ hi) injI_cof_levelMono

/-! ### Closure properties -/

instance : levelMono.IsStableUnderRetracts where
  of_retract {X Y X' Y'} {f f'} h hf n :=
    (MorphismProperty.monomorphisms SSet.{0}).of_retract (h.map (levF n)) (hf n)

/-! ### The model structure -/

/-- Injective weak equivalences = level weak equivalences. -/
@[instance_reducible]
def injW : CategoryWithWeakEquivalences SymmetricSpectrum := ⟨levelW⟩

/-- Injective fibrations. -/
@[instance_reducible]
def injF : CategoryWithFibrations SymmetricSpectrum := ⟨injFib⟩

/-- Injective cofibrations = level monomorphisms. -/
@[instance_reducible]
def injC : CategoryWithCofibrations SymmetricSpectrum := ⟨levelMono⟩

section

attribute [local instance] injW injF injC

lemma inj_weakEquivalences_eq : weakEquivalences SymmetricSpectrum = levelW := rfl
lemma inj_fibrations_eq : fibrations SymmetricSpectrum = injFib := rfl
lemma inj_cofibrations_eq : cofibrations SymmetricSpectrum = levelMono := rfl

lemma inj_trivFib_iff {X Y : SymmetricSpectrum} (p : X ⟶ Y) :
    trivialFibrations SymmetricSpectrum p ↔ levelMono.rlp p := injTrivFib_iff p

lemma inj_trivCof_eq : trivialCofibrations SymmetricSpectrum = levelTrivMono := rfl

instance : HasFunctorialFactorization (cofibrations SymmetricSpectrum)
    (trivialFibrations SymmetricSpectrum) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData injI.rlp.llp injI.rlp).ofLE injI_cof_levelMono
      (fun _ _ p hp => (inj_trivFib_iff p).2 (injI_rlp_eq ▸ hp))⟩

instance : HasFunctorialFactorization (trivialCofibrations SymmetricSpectrum)
    (fibrations SymmetricSpectrum) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData injJ.rlp.llp injJ.rlp).ofLE injJ_cof_levelTrivMono
      (fun _ _ p hp => levelTrivMono_rlp_of_injJ p hp)⟩

/-- **The injective level model structure** on symmetric spectra. -/
@[instance_reducible]
noncomputable def injLevelModel : ModelCategory SymmetricSpectrum where
  categoryWithFibrations := injF
  categoryWithCofibrations := injC
  categoryWithWeakEquivalences := injW
  cm2 := inferInstanceAs levelW.HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs levelW.IsStableUnderRetracts
  cm3b := inferInstanceAs (levelTrivMono.rlp).IsStableUnderRetracts
  cm3c := inferInstanceAs levelMono.IsStableUnderRetracts
  cm4a i p _ _ hp := hp.mem _
    (⟨Cofibration.mem, WeakEquivalence.mem⟩ : trivialCofibrations SymmetricSpectrum i)
  cm4b i p hi _ _ := (injTrivFib_iff p).1
    (⟨Fibration.mem, WeakEquivalence.mem⟩ : trivialFibrations SymmetricSpectrum p) _ hi.mem

end

/-! ### Consequences -/

section

attribute [local instance] injLevelModel

/-- **Every object is cofibrant** in the injective model. -/
theorem inj_isCofibrant (E : SymmetricSpectrum) : IsCofibrant E := by
  rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff]
  exact levelMono_initial E

/-- **Injective replacement**: every spectrum embeds level weakly into an injective-fibrant
spectrum (the `𝓙`-factorization of `E ⟶ *`). -/
theorem injLevel_replacement (E : SymmetricSpectrum) :
    ∃ (R : SymmetricSpectrum) (e : E ⟶ R), levelMono e ∧ levelW e ∧ injFib (terminal.from R) := by
  let h := factorizationData injJ.rlp.llp injJ.rlp (terminal.from E)
  have hi := injJ_cof_levelTrivMono _ h.hi
  refine ⟨h.Z, h.i, hi.1, hi.2, ?_⟩
  have : terminal.from h.Z = h.p := terminal.hom_ext _ _
  rw [this]
  exact levelTrivMono_rlp_of_injJ _ h.hp

end

end

end StableAdams.SectionedFibrationClassification.SymSp.Inj
