module

public import StableAdams.AlgebraicTopology.Picard.PLocal.PicardSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Picard group of `p`-local spectra under the actual smash

* `CompMon p`, `compMon`: the component monoid of the relative core of the actual presentation;
* `cls`, **`cls_eq_iff`**, **`cls_mul`** (`cls (X ∧ Y) = cls X * cls Y`), **`cls_one`** (`cls S = 1`),
  `cls_isUnit`, **`units_eq_cls`**: classes of smash-invertible spectra are exactly the units;
* `picMk`, `toUnits`, **`toUnits_bijective`**, `picGroup`, **`mul_mk`** (the group law is the actual smash), **`one_mk`**
  (the unit is the sphere), **`picUnitsEquiv`**: `PicSet p ≃* (π₀ core)ˣ`.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.PicardGammaSpace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

variable (p : ℕ)

/-- The components of the relative core over `⟨1⟩`. -/
abbrev CompMon : Type 1 := (CommaRect.Eb (InvertiblePresentation.coreProjection (pres p)) (CoCart.pt 1) : SSet.{1}).π₀

/-- The component monoid. -/
instance compMon : CommMonoid (CompMon p) :=
  InvertibleComponents.componentMonoid _ (InvertiblePresentation.core_left (pres p) (pres_monoidal p))
    (InvertiblePresentation.core_monoidal (pres p) (pres_monoidal p))

/-- The class of a spectrum: the component of its singleton family. -/
def cls (X : CofSp) : CompMon p := π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p ((sing1 (C := CofSp)).obj X)))

theorem cls_eq_iff (X X' : CofSp) :
    cls p X = cls p X' ↔ Nonempty ((WCW (WJp p)).Q.obj X ≅ (WCW (WJp p)).Q.obj X') :=
  (core_vtx_iff_spectra p _ _).trans
    ⟨fun ⟨i⟩ => ⟨(sing1_iso p _).symm ≪≫ i ≪≫ sing1_iso p _⟩,
      fun ⟨i⟩ => ⟨sing1_iso p _ ≪≫ i ≪≫ (sing1_iso p _).symm⟩⟩

set_option maxHeartbeats 1000000 in
/-- **Classes are multiplicative for the actual smash.** -/
theorem cls_mul (X Y : CofSp) : cls p (X ⊗ Y) = cls p X * cls p Y := by
  have e := InvertibleComponents.tensor_component _ (InvertiblePresentation.core_left (pres p) (pres_monoidal p))
    (InvertiblePresentation.core_monoidal (pres p) (pres_monoidal p)) _ _ _ (tensor_sing1 p X Y)
  refine Eq.trans ?_ e.symm
  refine (core_vtx_iff_spectra p _ _).2 ⟨?_⟩
  rw [fib1_sing1, fib1_fold_pair]
  exact qIso p (ρ_ (X ⊗ Y) ≪≫ whiskerLeftIso X (ρ_ Y).symm)

/-- **The class of the sphere is the unit.** -/
theorem cls_one : cls p (𝟙_ CofSp) = 1 := by
  have e := InvertibleComponents.unit_component _ (InvertiblePresentation.core_left (pres p) (pres_monoidal p))
    (InvertiblePresentation.core_monoidal (pres p) (pres_monoidal p)) _ (unit_vtx p emptyFam)
  refine Eq.trans ?_ e
  refine (core_vtx_iff_spectra p _ _).2 ⟨?_⟩
  rw [fib1_sing1, fib1_unitFam]
  exact qIso p (ρ_ (𝟙_ CofSp))

theorem cls_isUnit (X : {X : CofSp // IsPicSpectrum p X}) : IsUnit (cls p X.1) := sing1_invertible p X

/-- **Every unit of the component monoid is the class of a smash-invertible spectrum.** -/
theorem units_eq_cls (u : CompMon p) (hu : IsUnit u) : ∃ X : {X : CofSp // IsPicSpectrum p X}, cls p X.1 = u := by
  obtain ⟨w, rfl⟩ := π₀.mk_surjective u
  obtain ⟨v, rfl⟩ := coreV_surjective (pres_monoidal p) 1 w
  obtain ⟨A, rfl⟩ := lvn_surjective p 1 v
  have hA : IsInvertible p (vtx p A) := hu
  refine ⟨⟨(fib1 (C := CofSp)).obj A, (isInvertible_vtx_iff_smash p A).1 hA⟩, ?_⟩
  exact (core_vtx_iff_spectra p _ _).2 ⟨sing1_iso p _⟩

/-- The class in the Picard set of a smash-invertible spectrum. -/
def picMk (X : {X : CofSp // IsPicSpectrum p X}) : PicSet p := Quotient.mk (picSetoid p) X

/-- The class of a Picard element as a unit. -/
def toUnits : PicSet p → (CompMon p)ˣ :=
  Quotient.lift (fun X => (cls_isUnit p X).unit) fun X X' h => Units.ext ((cls_eq_iff p X.1 X'.1).2 h)

theorem toUnits_mk (X : {X : CofSp // IsPicSpectrum p X}) : (toUnits p (Quotient.mk _ X) : CompMon p) = cls p X.1 :=
  rfl

theorem toUnits_bijective : Function.Bijective (toUnits p) := by
  constructor
  · rintro ⟨X⟩ ⟨X'⟩ h
    exact Quotient.sound ((cls_eq_iff p X.1 X'.1).1 (congrArg Units.val h))
  · intro u
    obtain ⟨X, hX⟩ := units_eq_cls p u u.isUnit
    exact ⟨Quotient.mk _ X, Units.ext hX⟩

/-- **The Picard group** of `p`-local spectra. -/
instance picGroup : CommGroup (PicSet p) := (Equiv.ofBijective _ (toUnits_bijective p)).commGroup

theorem toUnits_mul (a b : PicSet p) : toUnits p (a * b) = toUnits p a * toUnits p b :=
  (Equiv.ofBijective _ (toUnits_bijective p)).apply_symm_apply _

theorem toUnits_one : toUnits p 1 = 1 := (Equiv.ofBijective _ (toUnits_bijective p)).apply_symm_apply _

/-- **The group law is the actual smash.** -/
theorem mul_mk (X Y : {X : CofSp // IsPicSpectrum p X}) :
    picMk p X * picMk p Y = picMk p ⟨X.1 ⊗ Y.1, isPic_tensor p X Y⟩ := by
  apply (toUnits_bijective p).1
  rw [toUnits_mul]
  exact Units.ext (cls_mul p X.1 Y.1).symm

/-- **The unit is the sphere.** -/
theorem one_mk : (1 : PicSet p) = picMk p ⟨𝟙_ CofSp, isPic_unit p⟩ := by
  apply (toUnits_bijective p).1
  rw [toUnits_one]
  exact Units.ext (cls_one p).symm

/-- **The Picard group is the group of units of the component monoid.** -/
def picUnitsEquiv : PicSet p ≃* (CompMon p)ˣ :=
  MulEquiv.mk' (Equiv.ofBijective _ (toUnits_bijective p)) (toUnits_mul p)

end StableAdams.AlgebraicPermutativeCategories.PicardCore
