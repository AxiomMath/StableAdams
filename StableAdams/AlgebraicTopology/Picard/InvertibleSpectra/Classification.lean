module

public import StableAdams.AlgebraicTopology.Picard.PLocal.PicardGroup
public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereRecognition
import StableAdams.AlgebraicTopology.Spectra.Homology.Bockstein.InvertibleLine
import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional classification of invertible `p`-local spectra

`R = ℤ_(p)` (`Rl p` is literally `StableAdams.ArithmeticFractureSquare.PLocal.R p`, `Rl_eq`), `p` prime (including `p = 2`).

* **`invertible_sphere_classification`**: for an actual tensor inverse `e : [X] ⊗ [Y] ≅ 𝟙` in `HP p`, there is a
  unique `d : ℤ` with `[X] ≅ [sph d]`, and then `[Y] ≅ [sph (-d)]`. The integral homology line is
  `StableAdams.AlgebraicPermutativeCategories.CoefBockstein.invertible_homologyLine` (for the same `e`); its first two clauses feed
  `invertible_classification_left`. No homology, finiteness or classification premise remains.
* **`hpObjRep`**, **`HP_invertible_classification`**: every object of `HP p` is `[A]` for an actual cofibrant `A`
  (essential surjectivity of the localization, and `qCofIsoP` comparing `[QA]` with `[A]`); every invertible object
  of `HP p` is uniquely `[sph d]`, with inverse `[sph (-d)]`.
* **`HPPic p`**: the actual isomorphism classes of invertible objects of `HP p`; **`hpDeg`**, **`hpPicEquiv`**:
  `HPPic p ≃ ℤ`, `d ↦ [sph d]`; with the laws **`hpDeg_tensor`**, **`hpDeg_unit`**,
  **`hpDeg_suspUnit`**, **`hpDeg_susp`**.
* **`picSetToHP`**, **`picSetDegree`**: the generic Picard set `PicSet p` (smash-invertible cofibrant spectra
  modulo isomorphism in the same localization) maps bijectively to `HPPic p`, and
  **`picSetDegreeMulEquiv : PicSet p ≃* Multiplicative ℤ`** (group law = actual smash, `mul_mk`, `one_mk`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.ModStab

variable (p : ℕ)

variable [Fact p.Prime]

theorem Rl_eq : Rl p = StableAdams.ArithmeticFractureSquare.PLocal.R p := rfl

/-! ### The unconditional representative classification -/

/-- **Unconditional classification of an invertible `p`-local spectrum and its inverse.** -/
theorem invertible_sphere_classification {X Y : SymmetricSpectrum}
    (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) :
    ∃! d : ℤ, Nonempty ((cofReplP p).obj X ≅ (cofReplP p).obj (sph d)) ∧
      Nonempty ((cofReplP p).obj Y ≅ (cofReplP p).obj (sph (-d))) := by
  obtain ⟨d, ⟨h0, hR, -, -⟩, -⟩ := StableAdams.AlgebraicPermutativeCategories.CoefBockstein.invertible_homologyLine p e
  obtain ⟨hX, hY, hu, -⟩ := invertible_classification_left p e d h0 hR
  exact ⟨d, ⟨hX, hY⟩, fun k hk => hu k hk.1⟩

/-! ### All invertible objects of `HP p` -/

omit [Fact p.Prime] in
/-- **Every object of `HP p` is the class of an actual cofibrant spectrum.** -/
theorem hpObjRep (Z : HP p) : ∃ A : CofSp, Nonempty (obP p A ≅ Z) :=
  haveI := Localization.essSurj (obPF p) (cofLocW p)
  ⟨(obPF p).objPreimage Z, ⟨(obPF p).objObjPreimageIso Z⟩⟩

/-- `[QA] ≅ [A]` for a cofibrant `A`. -/
def cofReplIso (A : CofSp) : (cofReplP p).obj A.obj ≅ obP p A := (qCofIsoP p).app A

/-- **Every invertible object of `HP p` is a unique sphere `[sph d]`, with inverse `[sph (-d)]`.** -/
theorem HP_invertible_classification (Z W : HP p) (e : Z ⊗ W ≅ 𝟙_ (HP p)) :
    ∃! d : ℤ, Nonempty (Z ≅ (cofReplP p).obj (sph d)) ∧ Nonempty (W ≅ (cofReplP p).obj (sph (-d))) := by
  obtain ⟨A, ⟨eA⟩⟩ := hpObjRep p Z
  obtain ⟨B, ⟨eB⟩⟩ := hpObjRep p W
  let fA : (cofReplP p).obj A.obj ≅ Z := cofReplIso p A ≪≫ eA
  let fB : (cofReplP p).obj B.obj ≅ W := cofReplIso p B ≪≫ eB
  obtain ⟨d, ⟨⟨iX⟩, ⟨iY⟩⟩, hu⟩ := invertible_sphere_classification p (tensorIso fA fB ≪≫ e)
  refine ⟨d, ⟨⟨fA.symm ≪≫ iX⟩, ⟨fB.symm ≪≫ iY⟩⟩, fun k hk => ?_⟩
  obtain ⟨⟨jX⟩, _⟩ := hk
  exact (invertible_degree_unique p A.obj iX (fA ≪≫ jX)).symm

/-! ### The actual isomorphism classes of invertible objects -/

/-- Invertible objects of `HP p`. -/
def IsInvHP (Z : HP p) : Prop := ∃ W : HP p, Nonempty (Z ⊗ W ≅ 𝟙_ (HP p))

/-- Isomorphism of invertible objects of `HP p`. -/
def hpPicSetoid : Setoid {Z : HP p // IsInvHP p Z} where
  r Z Z' := Nonempty (Z.1 ≅ Z'.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩

/-- **The actual isomorphism classes of invertible objects of `HP p`.** -/
def HPPic : Type _ := Quotient (hpPicSetoid p)

omit [Fact p.Prime] in
theorem sph_isInv (d : ℤ) : IsInvHP p ((cofReplP p).obj (sph d)) := ⟨_, ⟨sphInvP p d⟩⟩

/-- The class of `[sph d]`. -/
def hpSph (d : ℤ) : HPPic p := Quotient.mk _ ⟨_, sph_isInv p d⟩

theorem exists_deg (Z : {Z : HP p // IsInvHP p Z}) : ∃ d : ℤ, Nonempty (Z.1 ≅ (cofReplP p).obj (sph d)) := by
  obtain ⟨W, ⟨e⟩⟩ := Z.2
  obtain ⟨d, ⟨h, -⟩, -⟩ := HP_invertible_classification p Z.1 W e
  exact ⟨d, h⟩

theorem deg_unique {Z : HP p} {d d' : ℤ} (h : Nonempty (Z ≅ (cofReplP p).obj (sph d)))
    (h' : Nonempty (Z ≅ (cofReplP p).obj (sph d'))) : d = d' :=
  sph_shift_injective p ⟨h.some.symm ≪≫ h'.some⟩

/-- **The sphere degree of an invertible class.** -/
def hpDeg : HPPic p → ℤ :=
  Quotient.lift (fun Z => Classical.choose (exists_deg p Z)) fun Z Z' ⟨i⟩ =>
    deg_unique p (Classical.choose_spec (exists_deg p Z))
      ⟨i ≪≫ (Classical.choose_spec (exists_deg p Z')).some⟩

theorem hpDeg_spec (Z : {Z : HP p // IsInvHP p Z}) {d : ℤ} (h : Nonempty (Z.1 ≅ (cofReplP p).obj (sph d))) :
    hpDeg p (Quotient.mk _ Z) = d :=
  deg_unique p (Classical.choose_spec (exists_deg p Z)) h

theorem hpDeg_sph (d : ℤ) : hpDeg p (hpSph p d) = d := hpDeg_spec p _ ⟨Iso.refl _⟩

theorem hpSph_deg (z : HPPic p) : hpSph p (hpDeg p z) = z := by
  induction z using Quotient.inductionOn with
  | h Z =>
    apply Quotient.sound
    exact ⟨(Classical.choose_spec (exists_deg p Z)).some.symm⟩

/-- **The sphere-shift bijection** `HPPic p ≃ ℤ`. -/
def hpPicEquiv : HPPic p ≃ ℤ where
  toFun := hpDeg p
  invFun := hpSph p
  left_inv := hpSph_deg p
  right_inv := hpDeg_sph p

/-! ### The laws -/

theorem tensor_isInv {Z Z' : HP p} (h : IsInvHP p Z) (h' : IsInvHP p Z') : IsInvHP p (Z ⊗ Z') := by
  obtain ⟨d, ⟨i⟩⟩ := exists_deg p ⟨Z, h⟩
  obtain ⟨d', ⟨i'⟩⟩ := exists_deg p ⟨Z', h'⟩
  exact ⟨_, ⟨whiskerRightIso (tensorIso i i' ≪≫ sphMulP p d d') _ ≪≫ sphInvP p (d + d')⟩⟩

/-- **Tensor law**: the degree of `Z ⊗ Z'` is the sum of the degrees. -/
theorem hpDeg_tensor {Z Z' : HP p} (h : IsInvHP p Z) (h' : IsInvHP p Z') :
    hpDeg p (Quotient.mk _ ⟨Z ⊗ Z', tensor_isInv p h h'⟩) =
      hpDeg p (Quotient.mk _ ⟨Z, h⟩) + hpDeg p (Quotient.mk _ ⟨Z', h'⟩) := by
  obtain ⟨d, ⟨i⟩⟩ := exists_deg p ⟨Z, h⟩
  obtain ⟨d', ⟨i'⟩⟩ := exists_deg p ⟨Z', h'⟩
  rw [hpDeg_spec p ⟨Z, h⟩ ⟨i⟩, hpDeg_spec p ⟨Z', h'⟩ ⟨i'⟩]
  exact hpDeg_spec p _ ⟨tensorIso i i' ≪≫ sphMulP p d d'⟩

omit [Fact p.Prime] in
theorem unit_isInv : IsInvHP p (𝟙_ (HP p)) := ⟨_, ⟨λ_ _⟩⟩

/-- **Unit law**: the unit has degree `0`. -/
theorem hpDeg_unit : hpDeg p (Quotient.mk _ ⟨𝟙_ (HP p), unit_isInv p⟩) = 0 := hpDeg_spec p _ ⟨unitHP p⟩

omit [Fact p.Prime] in
theorem suspUnit_isInv : IsInvHP p (obP p (SA (𝟙_ CofSp))) := ⟨_, ⟨whiskerRightIso (suspUnitHP p) _ ≪≫ sphInvP p 1⟩⟩

/-- **Suspension law**: the suspension of the unit has degree `1`. -/
theorem hpDeg_suspUnit : hpDeg p (Quotient.mk _ ⟨obP p (SA (𝟙_ CofSp)), suspUnit_isInv p⟩) = 1 :=
  hpDeg_spec p _ ⟨suspUnitHP p⟩

theorem susp_isInv (A : CofSp) (h : IsInvHP p (obP p A)) : IsInvHP p (obP p (SA A)) :=
  ⟨_, ⟨whiskerRightIso (suspHP p A) _ ≪≫ whiskerRightIso (tensorIso (Iso.refl _)
    (exists_deg p ⟨_, h⟩).choose_spec.some) _ ≪≫ whiskerRightIso (sphMulP p _ _) _ ≪≫ sphInvP p _⟩⟩

/-- **Suspension law**: the actual suspension raises the degree by one. -/
theorem hpDeg_susp (A : CofSp) (h : IsInvHP p (obP p A)) :
    hpDeg p (Quotient.mk _ ⟨obP p (SA A), susp_isInv p A h⟩) = hpDeg p (Quotient.mk _ ⟨obP p A, h⟩) + 1 := by
  obtain ⟨d, ⟨i⟩⟩ := exists_deg p ⟨_, h⟩
  rw [hpDeg_spec p ⟨_, h⟩ ⟨i⟩]
  exact hpDeg_spec p _ (susp_shift p A i)

/-! ### Comparison with the generic Picard set -/

open StableAdams.AlgebraicPermutativeCategories.PicardCore

omit [Fact p.Prime] in
theorem isInv_of_isPic (X : CofSp) (h : IsPicSpectrum p X) : IsInvHP p (obP p X) := by
  obtain ⟨Y, ⟨i⟩⟩ := h
  exact ⟨obP p Y, ⟨Functor.Monoidal.μIso (obPF p) X Y ≪≫ i ≪≫ (εP p).symm⟩⟩

omit [Fact p.Prime] in
theorem isPic_of_isInv (X : CofSp) (h : IsInvHP p (obP p X)) : IsPicSpectrum p X := by
  obtain ⟨W, ⟨e⟩⟩ := h
  obtain ⟨B, ⟨eB⟩⟩ := hpObjRep p W
  let i : obP p (X ⊗ B) ≅ obP p (𝟙_ CofSp) :=
    (Functor.Monoidal.μIso (obPF p) X B).symm ≪≫ whiskerLeftIso _ eB ≪≫ e ≪≫ εP p
  exact ⟨B, ⟨i⟩⟩

/-- **The generic Picard set maps to the actual isomorphism classes of invertible objects of `HP p`.** -/
def picSetToHP : PicSet p → HPPic p :=
  Quotient.map (fun X => ⟨obP p X.1, isInv_of_isPic p X.1 X.2⟩) fun _ _ h => h

omit [Fact p.Prime] in
theorem picSetToHP_bijective : Function.Bijective (picSetToHP p) := by
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · induction a using Quotient.inductionOn with
    | h X =>
      induction b using Quotient.inductionOn with
      | h X' =>
        have h := Quotient.exact (show (Quotient.mk (hpPicSetoid p)
          ⟨obP p X.1, isInv_of_isPic p X.1 X.2⟩) = Quotient.mk _ ⟨obP p X'.1, isInv_of_isPic p X'.1 X'.2⟩ from hab)
        exact Quotient.sound h
  · induction z using Quotient.inductionOn with
    | h Z =>
      obtain ⟨A, ⟨eA⟩⟩ := hpObjRep p Z.1
      have hA : IsInvHP p (obP p A) := by
        obtain ⟨W, ⟨e⟩⟩ := Z.2
        exact ⟨W, ⟨whiskerRightIso eA _ ≪≫ e⟩⟩
      exact ⟨Quotient.mk _ ⟨A, isPic_of_isInv p A hA⟩, Quotient.sound ⟨eA⟩⟩

/-- **The degree on the generic Picard set.** -/
def picSetDegree : PicSet p → ℤ := fun a => hpDeg p (picSetToHP p a)

theorem picSetDegree_mul (a b : PicSet p) : picSetDegree p (a * b) = picSetDegree p a + picSetDegree p b := by
  induction a using Quotient.inductionOn with
  | h X =>
    induction b using Quotient.inductionOn with
    | h X' =>
      change hpDeg p (picSetToHP p (picMk p X * picMk p X')) = _
      rw [mul_mk]
      have h1 := hpDeg_tensor p (isInv_of_isPic p X.1 X.2) (isInv_of_isPic p X'.1 X'.2)
      have h2 : picSetToHP p (picMk p ⟨X.1 ⊗ X'.1, isPic_tensor p X X'⟩) =
          Quotient.mk _ ⟨obP p X.1 ⊗ obP p X'.1, tensor_isInv p (isInv_of_isPic p X.1 X.2)
            (isInv_of_isPic p X'.1 X'.2)⟩ :=
        Quotient.sound ⟨(Functor.Monoidal.μIso (obPF p) X.1 X'.1).symm⟩
      rw [h2, h1]
      rfl

theorem picSetDegree_one : picSetDegree p 1 = 0 := by
  rw [one_mk]
  have h : picSetToHP p (picMk p ⟨𝟙_ CofSp, isPic_unit p⟩) = Quotient.mk _ ⟨𝟙_ (HP p), unit_isInv p⟩ :=
    Quotient.sound ⟨(εP p).symm⟩
  change hpDeg p _ = 0
  rw [h, hpDeg_unit]

theorem picSetDegree_bijective : Function.Bijective (picSetDegree p) :=
  (hpPicEquiv p).bijective.comp (picSetToHP_bijective p)

/-- **`π₀ pic(S_(p)) ≅ ℤ`**: the Picard group of `p`-local spectra is infinite cyclic, the group law being
the actual smash and the sphere suspension `[Σ 𝟙]` having degree `1`. -/
def picSetDegreeMulEquiv : PicSet p ≃* Multiplicative ℤ :=
  MulEquiv.mk' ((Equiv.ofBijective _ (picSetDegree_bijective p)).trans Multiplicative.ofAdd)
    fun a b => by
      change Multiplicative.ofAdd (picSetDegree p (a * b)) =
        Multiplicative.ofAdd (picSetDegree p a) * Multiplicative.ofAdd (picSetDegree p b)
      rw [picSetDegree_mul, ofAdd_add]

end StableAdams.PLocalPicardGroup.InvertibleSpectra
