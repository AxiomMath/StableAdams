module

public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.EmbeddingRange
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeSequence
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.SingularCofiber
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.PuppeExactAtTarget
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness at the target of a strict cofiber square

**Generic part.** Let `h : A ⟶ B` be a projective cofibration of cofibrant spectra and
`IsPushout h 0 l b` an actual strict cofiber square with cofibrant corner `C`. Then:

* **`strictCofIso`**: `pushout h 0 ≅ C` (point-set);
* **`coneIso`**: `[C(h)] ≅ [C]` in `H` — the mapping cone `cofC h` compared with the strict cofiber by
  `cofiberAugmentation_weak`;
* **`coneIso_base`**: the cone inclusion `baseC h` followed by it is `[l]`;
* **`strictExact_target`**: for every integer `q`, the sequence `π_q A →[h] π_q B →[l] π_q C` is
  exact (`cofiberExactH_target`).

**Skeleton steps.** For a map `φ : P ⟶ Q` of spaces, a basepoint `x₀ : P` and a cofibrant `E`,
`stA`, `stB` and `stC` are the spectra `E ⊗ F₀ Sing P`, `E ⊗ F₀ Sing Q` and
`E ⊗ F₀ (Sing Q ⊔_{Sing (range φ)} Δ[0])`, with the first map `stH = E ◁ F₀ Sing φ` and the
quotient map `stL = E ◁ F₀ leftP`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.PLocalPicardGroup.InvertibleSpectra HomotopicalAlgebra StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open scoped ZeroObject
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.AlgebraicPermutativeCategories.CoefProduct.LesTarget

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

section Generic

variable {A B C : CofSp} (h : A.obj ⟶ B.obj) (hh : genI.rlp.llp h) {l : B.obj ⟶ C.obj}
  {b : (0 : SymmetricSpectrum) ⟶ C.obj} (hs : IsPushout h (0 : A.obj ⟶ 0) l b)

theorem cofHom_comp {X Y Z : CofSp} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    cofHom (X := X) (Y := Z) (f ≫ g) = cofHom (X := X) (Y := Y) f ≫ cofHom (X := Y) (Y := Z) g := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom, Hom.cofHom_hom]

/-- **The strict cofiber is the given corner.** -/
def strictCofIso : pushout h (0 : A.obj ⟶ (0 : SymmetricSpectrum)) ≅ C.obj :=
  (IsPushout.of_hasPushout h (0 : A.obj ⟶ (0 : SymmetricSpectrum))).isoIsPushout _ _ hs

theorem inl_strictCofIso : pushout.inl h (0 : A.obj ⟶ (0 : SymmetricSpectrum)) ≫ (strictCofIso h hs).hom = l :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

/-- The cone-to-cofiber comparison, as a map to `C`. -/
def coneToC : (cofC h).obj ⟶ C.obj := cofiberAugmentation h ≫ (strictCofIso h hs).hom

include hh in
theorem coneToC_weak : WOmega (coneToC h hs) :=
  WOmega.comp_mem _ _ (cofiberAugmentation_weak h A.property B.property hh)
    (WOmega.of_isIso _)

/-- **`[C(h)] ≅ [C]` in `H`.** -/
def coneIso : ob (cofC h) ≅ ob C := isoOfW (X := cofC h) (Y := C) (coneToC h hs) (coneToC_weak h hh hs)

/-- The cone inclusion `B ⟶ C(h)`. -/
abbrev baseIn : B.obj ⟶ (cofC h).obj := attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h

theorem base_coneToC : baseIn h ≫ coneToC h hs = l := by
  have e1 : baseIn h ≫ coneToC h hs =
      (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h ≫ cofiberAugmentation h) ≫
        (strictCofIso h hs).hom := (Category.assoc _ _ _).symm
  rw [e1, cofiberAugmentation_base]
  exact inl_strictCofIso h hs

/-- **The cone inclusion followed by the comparison is `[l]`.** -/
theorem coneIso_base :
    cofibrantToMonoidalHo.map (baseC h) ≫ (coneIso h hh hs).hom =
      cofibrantToMonoidalHo.map (cofHom (X := B) (Y := C) l) := by
  have e : baseC h ≫ cofHom (X := cofC h) (Y := C) (coneToC h hs) = cofHom (X := B) (Y := C) l := by
    apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
    simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom, Hom.cofHom_hom]
    exact base_coneToC h hs
  change _ ≫ cofibrantToMonoidalHo.map (cofHom (X := cofC h) (Y := C) (coneToC h hs)) = _
  rw [← Functor.map_comp, e]

theorem pmap_l (q : ℤ) (x : piH q (ob B)) :
    pmap q (cofibrantToMonoidalHo.map (cofHom (X := B) (Y := C) l)) x =
      pmap q (coneIso h hh hs).hom (pmap q (cofibrantToMonoidalHo.map (baseC h)) x) := by
  rw [← coneIso_base h hh hs, pmap_comp]

include hh hs in
/-- **Exactness at `B`.** -/
theorem strictExact_target (q : ℤ) :
    Function.Exact (pmap q (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h)))
      (pmap q (cofibrantToMonoidalHo.map (cofHom (X := B) (Y := C) l))) := by
  have e := cofiberExactH_target A B h q
  have hi := (pmap_iso_bijective q (coneIso h hh hs)).1
  intro y
  rw [pmap_l h hh hs, ← e y]
  constructor
  · intro hy
    exact hi (hy.trans (map_zero _).symm)
  · intro hy
    rw [hy, map_zero]

end Generic

section Steps

variable {P Q : TopCat.{0}} (φ : P ⟶ Q) (hφ : IsEmbedding φ) (x₀ : P) (E : CofSp)

/-- The source `E ⊗ F₀ Sing P`. -/
abbrev stA : CofSp := E ⊗ (fzF).obj (sT P x₀)

/-- The target `E ⊗ F₀ Sing Q`. -/
abbrev stB : CofSp := E ⊗ (fzF).obj (sT Q (φ x₀))

/-- The cofiber `E ⊗ F₀ (Sing Q ⊔_{Sing (range φ)} Δ[0])`. -/
abbrev stC : CofSp := E ⊗ (fzF).obj (cofP Q (range φ) (φ x₀) (stepPt_mem x₀))

/-- The first map `E ◁ F₀ Sing φ`. -/
abbrev stH : (stA x₀ E).obj ⟶ (stB φ x₀ E).obj := (smashF E.obj).map (singPtMap φ x₀)

/-- The quotient map `E ◁ F₀ leftP`. -/
abbrev stL : (stB φ x₀ E).obj ⟶ (stC φ x₀ E).obj := (smashF E.obj).map (leftP Q (range φ) (φ x₀) (stepPt_mem x₀))

end Steps

end StableAdams.ConnectiveComplexKTheory.CWTransport
