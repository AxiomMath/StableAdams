module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductAxiom
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual monoidal homotopy categories of cofibrant symmetric spectra

`Cof` is projective cofibrancy (`genI.rlp.llp (initial.to X)`), `SpC` its full subcategory (monoidal: the sphere is
cofibrant, `unit_cof`; cofibrant spectra are closed under `∧`, `tensor_cof`).  For `W` either `W_Ω` (stable
equivalences) or `W_{J_p}` (`p`-local equivalences), `Wc W` is `W` restricted to `SpC`.

* `CofMonoidal W`: smashing with a cofibrant spectrum preserves `W` between cofibrant spectra (actual instances
  `whiskerLeft_WOmega_of_cof`/`whiskerRight_WOmega_of_cof`, `whiskerLeft_WJp_of_cof`/`whiskerRight_WJp_of_cof`);
* **`HoC W`**: the localization `SpC[(Wc W)⁻¹]` with its localized **symmetric monoidal** structure
  (Mathlib `LocalizedMonoidal`, unit the image of the sphere);
* **`ell W : SpC ⥤ HoC W`**, the localization functor, with its monoidal comparison
  `mu W X Y : ℓX ⊗ ℓY ≅ ℓ(X ∧ Y)`;
* `Rc p`: the reflected sphere `Lc p 𝟙` as an object of `SpC`, and `etaS p : 𝟙 ⟶ Rc p`, the unit
  `centralUnit p 𝟙` as a map of `SpC`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty

noncomputable section

namespace StableAdams.SmashingLocalization.HoMon

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SmashingLocalization

/-- Projectively cofibrant spectra. -/
abbrev Cof : ObjectProperty SymmetricSpectrum := fun X => genI.rlp.llp (initial.to X)

instance : Cof.IsMonoidal where
  prop_unit := unit_cof
  prop_tensor _ _ h₁ h₂ := tensor_cof h₁ h₂

/-- The full subcategory of cofibrant spectra, with the induced symmetric monoidal structure. -/
abbrev SpC : Type 1 := Cof.FullSubcategory

/-- Classes of maps preserved by smashing with a cofibrant spectrum (between cofibrant spectra). -/
class CofMonoidal (W : MorphismProperty SymmetricSpectrum) : Prop where
  left {A X X' : SymmetricSpectrum} (hA : Cof A) (g : X' ⟶ X) (hX' : Cof X') (hX : Cof X) (hg : W g) :
    W (A ◁ g)
  right {A X X' : SymmetricSpectrum} (hA : Cof A) (g : X' ⟶ X) (hX' : Cof X') (hX : Cof X) (hg : W g) :
    W (g ▷ A)

instance : CofMonoidal WOmega where
  left hA g hX' hX hg := whiskerLeft_WOmega_of_cof hA g hX' hX hg
  right hA g hX' hX hg := whiskerRight_WOmega_of_cof hA g hX' hX hg

instance (p : ℕ) : CofMonoidal (WJp p) where
  left hA g hX' hX hg := whiskerLeft_WJp_of_cof p hA g hX' hX hg
  right hA g hX' hX hg := whiskerRight_WJp_of_cof p hA g hX' hX hg

variable (W : MorphismProperty SymmetricSpectrum) [W.IsMultiplicative] [CofMonoidal W]

/-- `W` between cofibrant spectra. -/
abbrev Wc : MorphismProperty SpC := W.inverseImage Cof.ι

instance : (Wc W).IsMultiplicative where
  id_mem X := W.id_mem X.obj
  comp_mem f g hf hg := W.comp_mem f.hom g.hom hf hg

instance : (Wc W).IsMonoidal where
  whiskerLeft := fun X {Y₁ Y₂} g hg => CofMonoidal.left X.2 g.hom Y₁.2 Y₂.2 hg
  whiskerRight := fun {X₁ X₂} f hf Y => CofMonoidal.right Y.2 f.hom X₁.2 X₂.2 hf

/-- **The homotopy category of cofibrant spectra at `W`**, with its localized symmetric monoidal structure. -/
abbrev HoC : Type _ := LocalizedMonoidal (Wc W).Q (Wc W) (Iso.refl ((Wc W).Q.obj (𝟙_ SpC)))

/-- **The actual localization functor** `ℓ : SpC ⥤ Ho`. -/
abbrev ell : SpC ⥤ HoC W := Localization.Monoidal.toMonoidalCategory (Wc W).Q (Wc W) (Iso.refl _)

instance : (ell W).IsLocalization (Wc W) := inferInstance

/-- **The monoidal comparison** `μ : ℓX ⊗ ℓY ≅ ℓ(X ∧ Y)`. -/
abbrev mu (X Y : SpC) : (ell W).obj X ⊗ (ell W).obj Y ≅ (ell W).obj (X ⊗ Y) :=
  Functor.Monoidal.μIso (ell W) X Y

/-! ### The reflected sphere and its unit -/

/-- `R = Lc p 𝟙` as a cofibrant spectrum. -/
abbrev Rc (p : ℕ) : SpC := ⟨Rp p, Rp_cof p⟩

/-- The actual unit `η = centralUnit p 𝟙 : 𝟙 ⟶ R` between cofibrant spectra. -/
abbrev etaS (p : ℕ) : 𝟙_ SpC ⟶ Rc p := ObjectProperty.homMk (centralUnit p (𝟙_ SymmetricSpectrum))

end StableAdams.SmashingLocalization.HoMon
