module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting against the `Ω`-test maps

For an injective-fibrant level-Kan `Ω`-spectrum `Z` and `m : ℕ` (`OmegaTestIdx`), `omegaTestSq`
is the cotensor corner square of `(∂Δ[m]₊ → Δ[m]₊, Z → *)`; `omegaTest` is the class of its
corner maps.

* `rlp_I_corner_of_app` (generic): a trivial restriction map gives a trivial corner map.
* `lift_cotTest_iff`, `lift_omegaTest_iff`: lifting `f` against a test map is lifting of
  `∂Δ[m] → Δ[m]` against the corner map of `Map(f, Z)`.
* `corner_lift_of_llp_omegaTest`: a map with the left lifting property against `omegaTest` has
  this boundary lifting property for every test object `Z` and every `m`.
-/

open CategoryTheory Limits Opposite MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- The test objects: injective-fibrant level-Kan `Ω`-spectra with a boundary degree. -/
def OmegaTestIdx : Type 1 :=
  {Z : SymmetricSpectrum // IsInjectiveFibrant Z ∧ IsLevelKan Z ∧ IsOmegaSpectrum Z} × ℕ

/-- The cotensor corner square of `(∂Δ[m]₊ → Δ[m]₊, Z → *)`. -/
noncomputable abbrev omegaTestSq (x : OmegaTestIdx) :=
  Functor.PullbackObjObj.ofHasPullback Gc (bdryPlus x.2) (terminal.from x.1.1)

/-- The test maps. -/
noncomputable def omegaTest : MorphismProperty SymmetricSpectrum :=
  MorphismProperty.ofHoms fun x : OmegaTestIdx => (omegaTestSq x).π

/-- For a mapping bifunctor with terminal values on the terminal object, a trivial restriction map
gives a trivial corner map (generic). -/
lemma rlp_I_corner_of_app {C : Type*} [Category C] [HasTerminal C]
    (G : Cᵒᵖ ⥤ C ⥤ PointedSSet.{0}) {A B : C} (f : A ⟶ B) (Z : C)
    (hT : ∀ X : C, IsTerminal ((G.obj (op X)).obj (⊤_ C)))
    (h : SSet.modelCategoryQuillen.I.rlp ((G.map f.op).app Z).right) :
    SSet.modelCategoryQuillen.I.rlp
      (Functor.PullbackObjObj.ofHasPullback G f (terminal.from Z)).π.right := by
  let sq := Functor.PullbackObjObj.ofHasPullback G f (terminal.from Z)
  haveI : IsIso ((G.map f.op).app (⊤_ C)) := isIso_of_isTerminal (hT B) (hT A) _
  haveI : IsIso sq.fst := by
    change IsIso (pullback.fst _ _)
    infer_instance
  have e : ((G.map f.op).app Z).right = sq.π.right ≫ sq.fst.right := by
    rw [← Under.comp_right, sq.π_fst]
  have : IsIso sq.fst.right := (CategoryTheory.Under.forget _).map_isIso sq.fst
  have e' : sq.π.right = ((G.map f.op).app Z).right ≫ inv sq.fst.right := by
    rw [e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e']
  exact SSet.modelCategoryQuillen.I.rlp.comp_mem _ _ h
    (MorphismProperty.rlp_of_isIso SSet.modelCategoryQuillen.I _)

/-- Lifting `f` against a cotensor corner map is boundary lifting against the corner of `Map(f, Z)`. -/
lemma lift_cotTest_iff {A B : SymmetricSpectrum} (f : A ⟶ B) (Z : SymmetricSpectrum) (m : ℕ) :
    HasLiftingProperty f
        (Functor.PullbackObjObj.ofHasPullback Gc (bdryPlus m) (terminal.from Z)).π ↔
      HasLiftingProperty (SSet.boundary.{0} m).ι (cornerMap f (terminal.from Z)) := by
  rw [← lift_cot_iff f (bdryPlus m) (terminal.from Z)
      (Functor.PullbackObjObj.ofHasPullback Gc (bdryPlus m) (terminal.from Z)),
    ← HasLiftingProperty.iff_of_arrow_iso_left (spPPIso f m) _, lift_spTensor_pp_iff]

/-- Lifting `f` against a test map is triviality of the boundary lifting of `Map(f, Z)`. -/
lemma lift_omegaTest_iff {A B : SymmetricSpectrum} (f : A ⟶ B) (x : OmegaTestIdx) :
    HasLiftingProperty f (omegaTestSq x).π ↔
      HasLiftingProperty (SSet.boundary.{0} x.2).ι (cornerMap f (terminal.from x.1.1)) :=
  lift_cotTest_iff f x.1.1 x.2

lemma llp_omegaTest_apply {A B : SymmetricSpectrum} {f : A ⟶ B} (hl : omegaTest.llp f)
    (x : OmegaTestIdx) : HasLiftingProperty f (omegaTestSq x).π :=
  hl _ (MorphismProperty.ofHoms.mk x)

lemma corner_lift_of_llp_omegaTest {A B : SymmetricSpectrum} {f : A ⟶ B} (hl : omegaTest.llp f)
    (Z : SymmetricSpectrum) (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) (m : ℕ) :
    HasLiftingProperty (SSet.boundary.{0} m).ι (cornerMap f (terminal.from Z)) :=
  (lift_cotTest_iff f Z m).1 (llp_omegaTest_apply hl ⟨⟨Z, hZ, hK, hΩ⟩, m⟩)

end StableAdams.ConnectiveComplexKTheory.SymStab
