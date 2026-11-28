module

public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvarianceCovariant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.PathFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.SuspensionInvariance
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.InternalHomInjectiveFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

/-!
# Flatness of cofibrant symmetric spectra

* `pp_free0_lift`, `pp_free_lift`: for a based monomorphism `j`, a level trivial monomorphism `g` and an injective
  fibration `p`, the pushout product `F_n j □ g` lifts against `p` (`F_n j ≅ F_n S⁰ ◁ F_0 j`, whiskering, the
  injective fibrancy of `[F_n S⁰, -]` and the injective cotensor corner);
* `pp_lift_of_cof`: the same for every projective cofibration in place of `F_n j` (transposition to the pullback
  hom);
* **`isInjectiveFibrant_ihom_of_cof`**: `[C, Z]` is injective fibrant for cofibrant `C` and injective fibrant `Z`;
* **`whiskerLeft_WOmega_of_cof'`**, **`whiskerRight_WOmega_of_cof'`**: smashing with a cofibrant spectrum
  preserves stable equivalences between *arbitrary* spectra.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed MorphismProperty

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath
open MonoidalCategory.Arrow StableAdams.SectionedFibrationClassification.SymSp.Inj

/-- `F_0 j □ g` lifts against injective fibrations. -/
theorem pp_free0_lift {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right) {A B : SymmetricSpectrum}
    (g : A ⟶ B) (hg : levelTrivMono g) {X Y : SymmetricSpectrum} (p : X ⟶ Y) (hp : injFib p) :
    HasLiftingProperty
      ((pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum 0).map j))).obj
        (CategoryTheory.Arrow.mk g)).hom p := by
  have h1 : HasLiftingProperty (ppSq g j).ι p := by
    rw [lift_cot_iff g j p (Functor.PullbackObjObj.ofHasPullback Gc j p)]
    exact injFib_corner j hj p hp _ g hg
  have h2 := (HasLiftingProperty.iff_of_arrow_iso_left (ppSqArrowIso g j) p).1 h1
  exact (HasLiftingProperty.iff_of_arrow_iso_left (PushoutProduct.braiding _ _) p).1 h2

theorem freeArrow_w (n : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    ((freeSpectrum n).obj (𝟙_ PointedSSet.{0}) ◁ (freeSpectrum 0).map j) ≫
        ((freeSmashIso n (𝟙_ _) L).hom ≫ (freeSpectrum n).map (λ_ L).hom) =
      ((freeSmashIso n (𝟙_ _) K).hom ≫ (freeSpectrum n).map (λ_ K).hom) ≫ (freeSpectrum n).map j := by
  have e := freeSmashIso_natural n (𝟙 (𝟙_ PointedSSet.{0})) j
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at e
  rw [← Category.assoc, e, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    leftUnitor_naturality]

/-- `F_n K ≅ F_n S⁰ ⊗ F_0 K`, as arrows for a map `j`. -/
def freeArrowIso (n : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    CategoryTheory.Arrow.mk ((freeSpectrum n).obj (𝟙_ PointedSSet.{0}) ◁ (freeSpectrum 0).map j) ≅
      CategoryTheory.Arrow.mk ((freeSpectrum n).map j) :=
  CategoryTheory.Arrow.isoMk (freeSmashIso n (𝟙_ _) K ≪≫ (freeSpectrum n).mapIso (λ_ K))
    (freeSmashIso n (𝟙_ _) L ≪≫ (freeSpectrum n).mapIso (λ_ L)) (freeArrow_w n j).symm

/-- `F_n j □ g` lifts against injective fibrations. -/
theorem pp_free_lift (n : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right)
    {A B : SymmetricSpectrum} (g : A ⟶ B) (hg : levelTrivMono g) {X Y : SymmetricSpectrum} (p : X ⟶ Y)
    (hp : injFib p) :
    HasLiftingProperty
      ((pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum n).map j))).obj
        (CategoryTheory.Arrow.mk g)).hom p := by
  let W := (freeSpectrum n).obj (𝟙_ PointedSSet.{0})
  have hq : injFib ((ihom W).map p) := StableAdams.DayProductLevelMono.injFib_ihomMap_free n (𝟙_ _) p hp
  have h0 := pp_free0_lift j hj g hg _ hq
  have h1 : HasLiftingProperty (W ◁ ((pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum 0).map j))).obj
      (CategoryTheory.Arrow.mk g)).hom) p :=
    ((ihom.adjunction W).hasLiftingProperty_iff _ p).2 h0
  have h2 := (HasLiftingProperty.iff_of_arrow_iso_left
    (PushoutProduct.whiskerLeftIso (W := W) (CategoryTheory.Arrow.mk ((freeSpectrum 0).map j))
      (CategoryTheory.Arrow.mk g)) p).1 h1
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    ((pushoutProduct.mapIso (freeArrowIso n j)).app (CategoryTheory.Arrow.mk g)) p).1 h2

/-- **Projective cofibrations push out against level trivial monos into injective-lifting maps.** -/
theorem pp_lift_of_cof {C D : SymmetricSpectrum} (f : C ⟶ D) (hf : genI.rlp.llp f) {A B : SymmetricSpectrum}
    (g : A ⟶ B) (hg : levelTrivMono g) {X Y : SymmetricSpectrum} (p : X ⟶ Y) (hp : injFib p) :
    HasLiftingProperty ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj (CategoryTheory.Arrow.mk g)).hom p := by
  rw [PushoutProduct.hasLiftingProperty_mk_iff']
  refine hf _ ?_
  rintro _ _ _ ⟨⟨n, m⟩⟩
  rw [← PushoutProduct.hasLiftingProperty_mk_iff']
  have : Mono (bdryPlus m).right := (plus_right_mono_weak (SSet.boundary.{0} m).ι).1
  exact pp_free_lift n (bdryPlus m) this g hg p hp

/-- `[⊥, Z]` is terminal. -/
def ihom_initial_isTerminal (Z : SymmetricSpectrum) : IsTerminal ((ihom (⊥_ SymmetricSpectrum)).obj Z) :=
  IsTerminal.ofUniqueHom
    (fun W => (ihom.adjunction _).homEquiv W Z ((tensor_initial_isInitial initialIsInitial W).to Z))
    (fun W _ => ((ihom.adjunction _).homEquiv W Z).symm.injective
      ((tensor_initial_isInitial initialIsInitial W).hom_ext _ _))

/-- **`[C, Z]` is injective fibrant** for cofibrant `C` and injective fibrant `Z`. -/
theorem isInjectiveFibrant_ihom_of_cof {C : SymmetricSpectrum} (hC : genI.rlp.llp (initial.to C))
    {Z : SymmetricSpectrum} (hZ : IsInjectiveFibrant Z) : IsInjectiveFibrant ((ihom C).obj Z) := by
  have hpre : injFib ((pre (initial.to C)).app Z) := fun A B g hg => by
    have h := pp_lift_of_cof _ hC g hg (terminal.from Z) hZ
    exact (PushoutProduct.hasLiftingProperty_mk_isTerminal_iff terminalIsTerminal).1 h
  have e : terminal.from ((ihom C).obj Z) =
      (pre (initial.to C)).app Z ≫ terminal.from ((ihom (⊥_ SymmetricSpectrum)).obj Z) :=
    terminal.hom_ext _ _
  have : IsIso (terminal.from ((ihom (⊥_ SymmetricSpectrum)).obj Z)) :=
    isIso_of_isTerminal (ihom_initial_isTerminal Z) terminalIsTerminal _
  change injFib (terminal.from ((ihom C).obj Z))
  rw [e]
  exact levelTrivMono.rlp.comp_mem _ _ hpre (MorphismProperty.rlp_of_isIso _ _)

/-- **Smashing with a cofibrant spectrum preserves stable equivalences between arbitrary spectra.** -/
theorem whiskerLeft_WOmega_of_cof' {C : SymmetricSpectrum} (hC : genI.rlp.llp (initial.to C))
    {X X' : SymmetricSpectrum} (g : X' ⟶ X) (hg : WOmega g) : WOmega (C ◁ g) := fun Z hZ hK hΩ => by
  have hI := isInjectiveFibrant_ihom_of_cof hC hZ
  have hJ := (rlp_genJ_terminal_iff_omega _).1
    (rlp_J_ihom_of_cof hC ((rlp_genJ_terminal_iff_omega Z).2 ⟨hK, hΩ⟩))
  exact (weak_whiskerLeft_iff C g Z).2 (hg _ hI hJ.1 hJ.2)

/-- The right-hand version, by the braiding. -/
theorem whiskerRight_WOmega_of_cof' {C : SymmetricSpectrum} (hC : genI.rlp.llp (initial.to C))
    {X X' : SymmetricSpectrum} (g : X' ⟶ X) (hg : WOmega g) : WOmega (g ▷ C) := by
  have h := whiskerLeft_WOmega_of_cof' hC g hg
  have e : g ▷ C = (β_ X' C).hom ≫ (C ◁ g) ≫ (β_ X C).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact WOmega.comp_mem _ _ (WOmega.of_iso _) (WOmega.comp_mem _ _ h (WOmega.of_iso (β_ X C).symm))

end StableAdams.ConnectiveComplexKTheory.ModStab
