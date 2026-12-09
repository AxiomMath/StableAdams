module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.TrivialCofibrations
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.InjectiveFibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.PushoutProduct
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Symmetric stable localizing-map conventions: the classes

Models: `SymmetricSpectrum = Mod SymmetricSequence.{0} sphere` (from Tau Ceti);
`genI`, `genJ0`, `genJ`, `genJp`, `lam`, `Cyl`, `cylIncl`, `cylRetr` from `StableAdams.SectionedFibrationClassification.SymSp`;
the mapping objects `Map(A, X) = MapG A X = spMap A X` (level zero of the module mapping equalizer);
the sequential forgetful functor `forgetSeq : SymmetricSpectrum ⥤ StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}` (first
sphere coordinate); the sequential stable groups `StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableFunctor q`
(an `AddCommGrpCat` colimit) and the realized `Ω`-spectrum notion
`StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsOmegaSpectrum` (realized adjoints `|Eₙ| → Ω|Eₙ₊₁|` weak homotopy equivalences).

* `IsInjectiveFibrant E`: `E ⟶ *` lifts against every level monomorphism that is a level weak map.
* `IsLevelKan E`: `E ⟶ *` is a levelwise Kan fibration.
* `IsOmegaSpectrum E`: every adjoint structure map `Eₙ → Ω Eₙ₊₁` of `U E` (the structure map of `E`
  in its first sphere coordinate), realized, is a weak homotopy equivalence.
* `WOmega f`: `Map(f, Z)` is a Kan–Quillen weak equivalence for every injective-fibrant level-Kan
  `Ω`-spectrum `Z`.
* `piSeq q = forgetSeq ⋙ stableFunctor q`, the naive groups `π_q^{seq} U(-)`.
* `IsPLocalOmegaSpectrum p E`: an `Ω`-spectrum on whose stable groups `π_q^{seq} U E` every positive
  integer prime to `p` acts bijectively.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

/-- `I = {F_n(∂Δ[m]₊ → Δ[m]₊)}`. -/
noncomputable abbrev I : MorphismProperty SymmetricSpectrum := genI

/-- `J₀ = {F_n(Λ^a[m]₊ → Δ[m]₊)}`. -/
noncomputable abbrev J₀ : MorphismProperty SymmetricSpectrum := genJ0

/-- `c_n : F_{n+1}C ⟶ Cyl(λ_n)`, the bottom inclusion of the tensor mapping cylinder of `λ_n`. -/
noncomputable abbrev c (n : ℕ) := cylIncl (lam n)

/-- `r_n : Cyl(λ_n) ⟶ F_n S⁰`, the cylinder retraction. -/
noncomputable abbrev r (n : ℕ) := cylRetr (lam n)

/-- `J = J₀ ∪ {c_n □ (∂Δ[m]₊ → Δ[m]₊)}`. -/
noncomputable abbrev J : MorphismProperty SymmetricSpectrum := genJ

/-- `J_p`. -/
noncomputable abbrev Jp (p : ℕ) : MorphismProperty SymmetricSpectrum := genJp p

/-- Injective-fibrant: the map to the point lifts against every level monomorphic level weak map. -/
def IsInjectiveFibrant (E : SymmetricSpectrum) : Prop := injFib (terminal.from E)

/-- Level Kan: the map to the point is a levelwise Kan fibration. -/
def IsLevelKan (E : SymmetricSpectrum) : Prop := levelF (terminal.from E)

/-- Injective-fibrant spectra are level Kan. -/
lemma IsInjectiveFibrant.isLevelKan {E : SymmetricSpectrum} (h : IsInjectiveFibrant E) :
    IsLevelKan E :=
  injFib_le_levelF _ h

/-- `Ω`-spectra of symmetric spectra: every realized adjoint structure map `|Eₙ| → Ω|Eₙ₊₁|` of `U E`
is a weak homotopy equivalence. -/
def IsOmegaSpectrum (E : SymmetricSpectrum) : Prop := (forgetSeq.obj E).IsOmegaSpectrum

lemma isOmegaSpectrum_iff (E : SymmetricSpectrum) :
    IsOmegaSpectrum E ↔ ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((forgetSeq.obj E).realAdjoint n) :=
  Iff.rfl

/-- `Map(f, Z) : Map(B, Z) ⟶ Map(A, Z)` for `f : A ⟶ B`. -/
noncomputable abbrev mapPre {A B : SymmetricSpectrum} (f : A ⟶ B) (Z : SymmetricSpectrum) :
    (spMap B).obj Z ⟶ (spMap A).obj Z :=
  (MapG.map f.op).app Z

/-- `W_Ω`: `Map(f, Z)` is weak for every injective-fibrant level-Kan `Ω`-spectrum `Z`. -/
def WOmega : MorphismProperty SymmetricSpectrum := fun _ _ f =>
  ∀ Z : SymmetricSpectrum, IsInjectiveFibrant Z → IsLevelKan Z → IsOmegaSpectrum Z →
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre f Z).right

/-- The naive groups `π_q^{seq} U(-)`. -/
noncomputable def piSeq (q : ℤ) : SymmetricSpectrum ⥤ AddCommGrpCat.{0} :=
  forgetSeq ⋙ StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableFunctor q

lemma piSeq_obj (q : ℤ) (E : SymmetricSpectrum) :
    (piSeq q).obj E = (forgetSeq.obj E).stableHomotopyGroup q := rfl

lemma piSeq_map (q : ℤ) {E F : SymmetricSpectrum} (f : E ⟶ F) :
    (piSeq q).map f = StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map f) q := rfl

end StableAdams.SectionedFibrationClassification.SymStab
