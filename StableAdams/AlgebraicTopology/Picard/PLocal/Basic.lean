module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.CofibrantSymmetricSpectra
public import StableAdams.AlgebraicTopology.Picard.Spectrum.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual central `p`-local Picard core and Picard spectrum

The actual presentation is the relative nerve `E_p = N(specY (W_{J_p})) → N(Fin_*)` of the localized sum
diagram of cofibrant symmetric spectra at the central class `W_{J_p}`
(`StableAdams.SymmetricMonoidalLocalization.CentralMonoidal.specJp_isSymMonPresentation`): active folds are the actual smash product,
the empty tensor is the sphere, and its fibre over `⟨1⟩` is the higher localization `L(CofSp, W_{J_p})`, identified
with `L(Sp, W_{J_p})` by `spec_fibre_sp_jInv`. The generic Picard construction (`StableAdams.PicardGammaSpace`) is
applied to this concrete `p`/`hm`.

* `pres p`, `pres_monoidal p`: the concrete presentation;
* `fibre p`, `fibreIso`: its fibre over `⟨1⟩`, the localized sum diagram at `⟨1⟩`;
* `core p`, **`core_kan`**, **`core_components`**, **`core_saturated`**: the invertible-object core
  of the actual localized fibre is a Kan complex, with its equivalence-class components and
  saturation;
* `gamma`, `spectrum`, `coreToZero`: the concrete Picard `Γ`-space and Picard spectrum, and the map
  of the core into the zeroth space of the spectrum.
-/

open CategoryTheory Limits Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet QCat

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.Shuffle StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

variable (p : ℕ)

/-- **The actual central `p`-local presentation** `N(specY W_{J_p}) → N(Fin_*)`. -/
abbrev pres := RelNerve.proj (specY (WJp p))

theorem pres_monoidal : CoCart.IsSymMonPresentation (pres p) := specJp_isSymMonPresentation p

/-- The actual localized fibre over `⟨1⟩`. -/
abbrev fibre : SSet.{1} := (CoCart.fib (pres p) (CoCart.vtx 1) : SSet.{1})

/-- **The fibre over `⟨1⟩` is the localized sum diagram at `⟨1⟩`.** -/
def fibreIso : fibre p ≅ (specY (WJp p)).obj (CoCart.pt 1) :=
  fibIso (specY (WJp p)) (CoCart.pt 1) (CoCart.vtx 1) (vtx_eq 1)

/-- **Invertible objects** of the actual localized fibre. -/
abbrev IsInvertible (x : (fibre p) _⦋0⦌) : Prop :=
  StableAdams.PicardGammaSpace.InvertiblePresentation.IsInvertible (pres p) (pres_monoidal p) x

/-- The full invertible subcategory of the actual fibre. -/
abbrev full := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull (pres p) (pres_monoidal p)

/-- **The invertible `p`-local core** `K_p`. -/
abbrev core : SSet.{1} := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleCore (pres p) (pres_monoidal p)

theorem core_kan : KanComplex (core p) :=
  StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleCore_kan (pres p) (pres_monoidal p)

/-- **Components of `K_p` are equivalence classes of invertible objects of the actual localized fibre.** -/
theorem core_components (x y : (full p : SSet.{1}) _⦋0⦌) :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    π₀.mk (Core.cv x) = π₀.mk (Core.cv y) ↔ CTest.EqRel (fibre p) x.val y.val :=
  StableAdams.PicardGammaSpace.InvertibleFiberCore.original_components (pres p) (pres_monoidal p) x y

/-- **Invertibility is invariant under equivalence.** -/
theorem core_saturated (x y : (fibre p) _⦋0⦌) :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    CTest.EqRel (fibre p) x y → IsInvertible p x → IsInvertible p y :=
  StableAdams.PicardGammaSpace.InvertibleFiberCore.original_predicate_saturated (pres p) (pres_monoidal p) x y

/-- **The concrete Picard `Γ`-space.** -/
abbrev gamma := StableAdams.PicardGammaSpace.PicardSpectrum.gamma (pres p) (pres_monoidal p)

/-- **The concrete Picard spectrum.** -/
abbrev spectrum := StableAdams.PicardGammaSpace.PicardSpectrum.spectrum (pres p) (pres_monoidal p)

/-- **`K_p` maps into the zeroth space of the Picard spectrum.** -/
abbrev coreToZero : core p ⟶ PtSSet.toSSet.obj ((spectrum p).E 0) :=
  StableAdams.PicardGammaSpace.PicardSpectrum.invertibleCoreToZero (pres p) (pres_monoidal p)

/-- **The localized fibre is the higher localization of all spectra at `W_{J_p}`**. -/
theorem fibre_localization :
    JInvPair (LMap (fib1 (C := StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric.CofSp)) (fib1_rel (WCW (WJp p))) ≫
      LMap (ObjectProperty.ι StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric.IsCof) (incl_rel (WJp p))) :=
  spec_fibre_sp_jInv (WJp p)

end StableAdams.AlgebraicPermutativeCategories.PicardCore
