module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Descent
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Tensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.Stable
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived tensor for every stable class with cofibrant whiskering

`CofW W` records the properties of a class `W` of maps of symmetric spectra used by the derived
tensor: level equivalences lie in `W`, `W` contains isomorphisms, satisfies the cancellation law
of a commutative square, is preserved by smashing maps between cofibrant spectra with a
cofibrant spectrum (on either side), and contains the actual `λ₀` comparison `invCirc`. It is
**proved** for `W_Ω` (`cofW_WOmega`) and for every `p`-local class `W_{J_p}` (`cofW_WJp`, Matrix
`whiskerLeft/Right_WJp_of_cof`, `WJp.of_fac_left`, `levelW_le_WJp`, `invCirc_WJp`); it is not
assumed for any concrete class.

For such `W` (in particular `W_{J_p}`):

* `q_W`, `Q_weakW`: the cofibrant replacement map `q` lies in `W`, and `Q` preserves `W`;
* `W_tensorHom`, `W_QQ`, `dT_relW`: the derived tensor `dT` is a relative functor for `W`;
* `W3W`: the weak maps of triples for `W`;
* `derivedTensorLW`: the curried derived tensor on `L(Sp, W)`, descended in both variables
  (`descF`); `derivedTensorLJp` is the `p`-local instance.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Simplicial Opposite

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.PW StableAdams.SymmetricMonoidalLocalization.StableMonoid

/-- The properties of a stable class used by the derived tensor and shifts. -/
class CofW (W : MorphismProperty SymmetricSpectrum) : Prop where
  levelW_le : levelW ≤ W
  iso : ∀ {X Y : SymmetricSpectrum} (e : X ≅ Y), W e.hom
  fac_left : ∀ {E B RE RB : SymmetricSpectrum} {q : E ⟶ B} {jE : E ⟶ RE} {jB : B ⟶ RB}
    {q' : RE ⟶ RB}, jE ≫ q' = q ≫ jB → W q' → W jB → W q → W jE
  wl : ∀ {A X X' : SymmetricSpectrum}, IsCof A → ∀ (g : X' ⟶ X), IsCof X' → IsCof X → W g →
    W (A ◁ g)
  wr : ∀ {A X X' : SymmetricSpectrum}, IsCof A → ∀ (g : X' ⟶ X), IsCof X' → IsCof X → W g →
    W (g ▷ A)
  invCirc_mem : W invCirc

instance cofW_WOmega : CofW WOmega where
  levelW_le := levelW_le_WOmega
  iso e := WOmega.of_iso e
  fac_left h hq' hjB hq := WOmega.of_fac_left h hq' hjB hq
  wl hA g hX' hX hg := whiskerLeft_WOmega_of_cof hA g hX' hX hg
  wr hA g hX' hX hg := whiskerRight_WOmega_of_cof hA g hX' hX hg
  invCirc_mem := invCirc_WOmega

instance cofW_WJp (p : ℕ) : CofW (WJp p) where
  levelW_le := levelW_le_WJp p
  iso e := MorphismProperty.of_isIso (WJp p) e.hom
  fac_left h hq' hjB hq := WJp.of_fac_left h hq' hjB hq
  wl hA g hX' hX hg := whiskerLeft_WJp_of_cof p hA g hX' hX hg
  wr hA g hX' hX hg := whiskerRight_WJp_of_cof p hA g hX' hX hg
  invCirc_mem := invCirc_WJp p

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

lemma q_W (X : SymmetricSpectrum) : W (cofRepπ.app X) :=
  CofW.levelW_le _ (levelW_of_rlp_genI _ (cofRepπ_rlp X))

variable {W}

/-- **`Q` preserves `W`.** -/
theorem Q_weakW {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : W f) : W (Q.map f) :=
  CofW.fac_left (cofRepπ.naturality f) (q_W W Y) hf (q_W W X)

lemma W_tensorHom {X₁ Y₁ X₂ Y₂ : SymmetricSpectrum} (hX₁ : IsCof X₁) (hY₁ : IsCof Y₁)
    (hX₂ : IsCof X₂) (hY₂ : IsCof Y₂) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hf : W f) (hg : W g) :
    W (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact W.comp_mem _ _ (CofW.wr hX₂ f hX₁ hY₁ hf) (CofW.wl hY₁ g hX₂ hY₂ hg)

lemma W_QQ {X₁ Y₁ X₂ Y₂ : SymmetricSpectrum} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hf : W f) (hg : W g) :
    W (Q.map f ⊗ₘ Q.map g) :=
  W_tensorHom (isCof_Q _) (isCof_Q _) (isCof_Q _) (isCof_Q _) _ _ (Q_weakW f hf) (Q_weakW g hg)

variable (W)

/-! ### Relativity of the actual functors -/

theorem dT_relW : W.prod W ≤ W.inverseImage dT := fun _ _ f hf => by
  rw [MorphismProperty.inverseImage_iff, dT_map]; exact W_QQ f.1 f.2 hf.1 hf.2

/-! ### Weak maps of triples -/

/-- Weak maps of triples for `W`. -/
abbrev W3W : MorphismProperty (SymmetricSpectrum × SymmetricSpectrum × SymmetricSpectrum) :=
  W.prod (W.prod W)

/-! ### Descent for `W` -/

/-- **The derived tensor on `L(Sp, W)`**, curried, descended in both variables. -/
abbrev derivedTensorLW : LL W ⟶ Fun (LL W) (LL W) := descF (W := W) (V := W) (U := W) (dT_relW W)

/-- The `p`-local instance: the derived tensor on `L(Sp, W_{J_p})`. -/
abbrev derivedTensorLJp (p : ℕ) : LL (WJp p) ⟶ Fun (LL (WJp p)) (LL (WJp p)) := derivedTensorLW (WJp p)

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
