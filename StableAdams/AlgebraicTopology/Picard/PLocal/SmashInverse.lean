module

public import StableAdams.AlgebraicTopology.Picard.PLocal.TensorUnit
import StableAdams.AlgebraicTopology.Picard.PLocal.FiberEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Invertible objects of the actual `p`-local fibre are smash-invertible `p`-local spectra

* `tensor_unique` (generic): the core class of a tensor depends only on the classes of its factors
  (`InvertibleComponents.tensor_component`);
* `singLoc`, `singLocIso`, `fibUIso`, **`w1_iso_iff`**: the fibre tensor `fib1` reflects isomorphisms of the ordinary
  localizations (inverse `sing1`, `sing1_rel`, `fibU_weak`);
* **`vtx_eqRel_iff_spectra`**, **`core_vtx_iff_spectra`**: components of `K_p` are isomorphism classes of `p`-local
  spectra in `(W_{J_p})⁻¹ CofSp`;
* `pairFam`, `fib1_pr0_pair`, `fib1_pr1_pair`, **`fib1_fold_pair`** (the active fold is the actual smash
  `X ∧ (Y ∧ S)`), `fib1_sing1`, **`tensor_sing1`**;
* **`isInvertible_sing1_iff`**, **`isInvertible_vtx_iff_smash`**: an actual object is invertible iff its fibre
  tensor `X` has a smash inverse, `X ∧ Y ≅ S` in `(W_{J_p})⁻¹ CofSp`.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.PicardGammaSpace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

section Generic

universe u

variable {E : SSet.{u}} (q : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation q)

/-- **Tensors are unique up to components**: the class of a tensor in the relative core depends only on the
classes of its factors. -/
theorem tensor_unique (x y z x' y' z' : (CoCart.fib q (CoCart.vtx 1) : SSet.{u}) _⦋0⦌)
    (h : InvertiblePresentation.Tensor q hm x y z) (h' : InvertiblePresentation.Tensor q hm x' y' z')
    (hx : π₀.mk (coreV q hm 1 x) = π₀.mk (coreV q hm 1 x'))
    (hy : π₀.mk (coreV q hm 1 y) = π₀.mk (coreV q hm 1 y')) :
    π₀.mk (coreV q hm 1 z) = π₀.mk (coreV q hm 1 z') := by
  have e := InvertibleComponents.tensor_component _ (InvertiblePresentation.core_left q hm)
    (InvertiblePresentation.core_monoidal q hm) _ _ _ h
  have e' := InvertibleComponents.tensor_component _ (InvertiblePresentation.core_left q hm)
    (InvertiblePresentation.core_monoidal q hm) _ _ _ h'
  letI := InvertibleComponents.componentMonoid _ (InvertiblePresentation.core_left q hm)
    (InvertiblePresentation.core_monoidal q hm)
  change π₀.mk (coreV q hm 1 x) * π₀.mk (coreV q hm 1 y) = π₀.mk (coreV q hm 1 z) at e
  change π₀.mk (coreV q hm 1 x') * π₀.mk (coreV q hm 1 y') = π₀.mk (coreV q hm 1 z') at e'
  rw [← e, ← e', hx, hy]

end Generic

variable (p : ℕ)

/-! ### The fibre tensor reflects isomorphisms of the ordinary localizations -/

/-- Singleton families on the ordinary localizations. -/
def singLoc : (WCW (WJp p)).Localization ⥤ (W1 p).Localization :=
  Localization.lift (sing1 (C := CofSp) ⋙ (W1 p).Q)
    (fun _ _ f hf => Localization.inverts (W1 p).Q (W1 p) _ (sing1_rel (WCW (WJp p)) (WCW_iso (WJp p)) f hf))
    (WCW (WJp p)).Q

def singLocIso (X : CofSp) : (singLoc p).obj ((WCW (WJp p)).Q.obj X) ≅ (W1 p).Q.obj ((sing1 (C := CofSp)).obj X) :=
  (Localization.fac _ _ (WCW (WJp p)).Q).app X

/-- `sing1 (fib1 A) ≅ A` in `(W_{J_p})⁻¹ (SObj CofSp 1)`. -/
def fibUIso (A : SObj CofSp 1) :
    (W1 p).Q.obj ((sing1 (C := CofSp)).obj ((fib1 (C := CofSp)).obj A)) ≅ (W1 p).Q.obj A :=
  have := Localization.inverts (W1 p).Q (W1 p) _ (fibU_weak (WCW (WJp p)) (WCW_iso (WJp p)) A)
  asIso ((W1 p).Q.map ((fibU (C := CofSp)).app A))

/-- **Isomorphism classes of labelled families over `⟨1⟩` are isomorphism classes of their fibre tensors** in the
ordinary central `p`-local localization. -/
theorem w1_iso_iff (A B : SObj CofSp 1) :
    Nonempty ((W1 p).Q.obj A ≅ (W1 p).Q.obj B) ↔
      Nonempty ((WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj A) ≅ (WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj B)) :=
  ⟨fun ⟨i⟩ => fibLoc_iso p i, fun ⟨j⟩ => ⟨(fibUIso p A).symm ≪≫ (singLocIso p _).symm ≪≫ (singLoc p).mapIso j ≪≫
    singLocIso p _ ≪≫ fibUIso p B⟩⟩

/-- **Components of `K_p` are isomorphism classes of `p`-local spectra**: `vtx A ∼ vtx B` in the actual fibre iff
`fib1 A ≅ fib1 B` in `(W_{J_p})⁻¹ CofSp`. -/
theorem vtx_eqRel_iff_spectra (A B : SObj CofSp 1) :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    CTest.EqRel (fibre p) (vtx p A) (vtx p B) ↔
      Nonempty ((WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj A) ≅ (WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj B)) :=
  (vtx_eqRel_iff p A B).trans (w1_iso_iff p A B)

/-- The spectrum-level class of a vertex. -/
theorem core_vtx_iff_spectra (A B : SObj CofSp 1) :
    π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p A)) = π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p B)) ↔
      Nonempty ((WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj A) ≅ (WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj B)) :=
  (core_vtx_iff p A B).trans (w1_iso_iff p A B)

/-! ### The pairing family and the actual smash -/

/-- **The pairing family** `(X, Y)` over `⟨2⟩`: `X` labelled `1`, `Y` labelled `2`. -/
def pairFam (X Y : CofSp) : SObj CofSp 2 := ⟨2, ![1, 2], ![X, Y]⟩

theorem fib1_pr0_pair (X Y : CofSp) : (fib1 (C := CofSp)).obj ((pushA pr0).obj (pairFam X Y)) = X ⊗ 𝟙_ CofSp := rfl

theorem fib1_pr1_pair (X Y : CofSp) : (fib1 (C := CofSp)).obj ((pushA pr1).obj (pairFam X Y)) = Y ⊗ 𝟙_ CofSp := rfl

set_option maxHeartbeats 1000000 in
/-- **The active fold of the pairing family is the actual smash** `X ∧ (Y ∧ S)`. -/
theorem fib1_fold_pair (X Y : CofSp) :
    (fib1 (C := CofSp)).obj ((pushA fold2).obj (pairFam X Y)) = X ⊗ (Y ⊗ 𝟙_ CofSp) := rfl

theorem fib1_sing1 (X : CofSp) : (fib1 (C := CofSp)).obj ((sing1 (C := CofSp)).obj X) = X ⊗ 𝟙_ CofSp := rfl

/-- The localization of a strict isomorphism of cofibrant spectra. -/
abbrev qIso {X Y : CofSp} (i : X ≅ Y) : (WCW (WJp p)).Q.obj X ≅ (WCW (WJp p)).Q.obj Y := (WCW (WJp p)).Q.mapIso i

/-- **The tensor of singleton families is the smash.** -/
theorem tensor_sing1 (X Y : CofSp) :
    InvertiblePresentation.Tensor (pres p) (pres_monoidal p) (vtx p ((sing1 (C := CofSp)).obj X))
      (vtx p ((sing1 (C := CofSp)).obj Y)) (vtx p ((pushA fold2).obj (pairFam X Y))) := by
  refine tensor_vtx p _ _ _ ((w1_iso_iff p _ _).2 ⟨?_⟩) ((w1_iso_iff p _ _).2 ⟨?_⟩)
  · rw [fib1_sing1, fib1_pr0_pair]
  · rw [fib1_sing1, fib1_pr1_pair]

/-- **Smash inverses**: the singleton family of `X` is invertible in the actual fibre iff `X` has a smash inverse
`X ∧ Y ≅ S` in the ordinary central `p`-local localization `(W_{J_p})⁻¹ CofSp`. -/
theorem isInvertible_sing1_iff (X : CofSp) :
    IsInvertible p (vtx p ((sing1 (C := CofSp)).obj X)) ↔
      ∃ Y : CofSp, Nonempty ((WCW (WJp p)).Q.obj (X ⊗ Y) ≅ (WCW (WJp p)).Q.obj (𝟙_ CofSp)) := by
  letI := (pres_monoidal p).1.1
  letI : (fibre p).Quasicategory := by
    rw [fibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
  have hfold : ∀ Y : CofSp, (WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj ((pushA fold2).obj (pairFam X Y))) ≅
      (WCW (WJp p)).Q.obj (X ⊗ Y) := fun Y => by
    rw [fib1_fold_pair]
    exact qIso p (whiskerLeftIso X (ρ_ Y))
  rw [IsInvertible, InvertiblePresentation.actual_inverse_original_iff]
  constructor
  · rintro ⟨y, z, e, ht, hu, he⟩
    obtain ⟨B, rfl⟩ := vtx_surjective p y
    obtain ⟨C, rfl⟩ := vtx_surjective p z
    obtain ⟨D, rfl⟩ := vtx_surjective p e
    let Y := (fib1 (C := CofSp)).obj B
    have hB : π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p B)) =
        π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p ((sing1 (C := CofSp)).obj Y))) :=
      (core_vtx_iff p _ _).2 ⟨(fibUIso p B).symm⟩
    have hz := tensor_unique (pres p) (pres_monoidal p) _ _ _ _ _ _ ht (tensor_sing1 p X Y) rfl hB
    have hD := (core_vtx_iff p _ _).2 (unit_vtx_cases p D hu emptyFam)
    have hCD := (eqRel_iff_core (pres_monoidal p) _ _).1 he
    obtain ⟨i⟩ := (core_vtx_iff_spectra p _ _).1 (hz.symm.trans (hCD.trans hD))
    exact ⟨Y, ⟨(hfold Y).symm ≪≫ i⟩⟩
  · rintro ⟨Y, ⟨i⟩⟩
    refine ⟨_, _, _, tensor_sing1 p X Y, unit_vtx p emptyFam, (vtx_eqRel_iff_spectra p _ _).2 ⟨hfold Y ≪≫ i⟩⟩

/-- **Every actual object is the singleton family of its fibre tensor**, up to equivalence. -/
theorem vtx_eqRel_sing1 (A : SObj CofSp 1) :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    CTest.EqRel (fibre p) (vtx p ((sing1 (C := CofSp)).obj ((fib1 (C := CofSp)).obj A))) (vtx p A) :=
  (vtx_eqRel_iff p _ _).2 ⟨fibUIso p A⟩

/-- **The actual Picard objects are the smash-invertible `p`-local spectra**: `vtx A` is invertible iff its fibre
tensor has a smash inverse up to isomorphism in `(W_{J_p})⁻¹ CofSp`. -/
theorem isInvertible_vtx_iff_smash (A : SObj CofSp 1) :
    IsInvertible p (vtx p A) ↔ ∃ Y : CofSp,
      Nonempty ((WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj A ⊗ Y) ≅ (WCW (WJp p)).Q.obj (𝟙_ CofSp)) := by
  rw [← isInvertible_sing1_iff]
  exact ⟨core_saturated p _ _ ((vtx_eqRel_iff p _ _).2 ⟨(fibUIso p A).symm⟩), core_saturated p _ _ (vtx_eqRel_sing1 p A)⟩

end StableAdams.AlgebraicPermutativeCategories.PicardCore
