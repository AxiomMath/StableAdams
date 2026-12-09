/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ExtensionByZero.OpenClosedSequence
public import StableAdams.Topology.Sheaves.DirectImage.FiniteMorphism
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiniteMapGerm
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The closed part of the constructible dévissage of `π_* 𝔽_p`

Let `i : Z ⟶ X` be a map of spaces. Pullback of constant sheaves is constant:
`i^* M_X ≅ M_Z` (`constPullIso`). This follows from uniqueness of left adjoints, since `i_*` preserves global
sections. When `i` is injective and closed with finite fibres, the restriction `M_X ⟶ i_* M_Z`, i.e. the unit
followed by `i_*` of that iso, is an epimorphism (`epi_restrC`, from `epi_cUnit`). This gives a short exact
sequence `0 ⟶ K ⟶ M_X ⟶ i_* M_Z ⟶ 0` (`restrSeq_shortExact`). Its pushforward along a finite closed
`π : X ⟶ Y` is again short exact (`pushRestrSeq_shortExact`), and its quotient term is the pushforward along the
composite `i ≫ π`.

For a finite map `β : B ⟶ A` of finite-type `ℂ`-algebras the point map `comapHom β` is finite
closed (`isFiniteClosed_comapHom`); for an ideal `J` of `A` the inclusion of the points of
`A ⧸ J` is injective (`injective_comapHom_quot`); and `comapHom` reverses composition
(`comapHom_comp`).

* `constPullIso`, `restrC`, **`epi_restrC`**, `restrSeq`, **`restrSeq_shortExact`**, `pushRestrSeq`,
  **`pushRestrSeq_shortExact`**;
* **`isFiniteClosed_comapHom`**, `injective_comapHom_quot`, `comapHom_comp`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

section top

variable {Z X Y : TopCat.{0}} (i : Z ⟶ X) (M : AddCommGrpCat.{0})

/-- `i_*` preserves global sections. -/
def pushSecIso :
    oPush i ⋙ (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤) ≅
      (sheafSections (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (op ⊤) :=
  Iso.refl _

/-- **The pullback of a constant sheaf is constant**, `i^* M_X ≅ M_Z`. -/
def constPullIso :
    (oPull i).obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) ≅
      (constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M :=
  (((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0} isTerminalTop).comp (oAdj i)).leftAdjointUniq
    ((constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{0} isTerminalTop).ofNatIsoRight
      (pushSecIso i).symm)).app M

/-- The restriction `M_X ⟶ i_* M_Z`. -/
def restrC : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M ⟶
    (oPush i).obj ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M) :=
  cUnit i _ ≫ (oPush i).map (constPullIso i M).hom

/-- **Restriction of a constant sheaf to a closed finite injective image is an epimorphism.** -/
theorem epi_restrC (hi : IsFiniteClosed i) (hinj : Function.Injective i) : Epi (restrC i M) := by
  have := epi_cUnit i hi hinj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)
  unfold restrC
  infer_instance

/-- `0 ⟶ ker ⟶ M_X ⟶ i_* M_Z ⟶ 0`. -/
def restrSeq : ShortComplex (OSh X) :=
  ShortComplex.mk (kernel.ι (restrC i M)) (restrC i M) (kernel.condition _)

/-- **The restriction sequence is short exact.** -/
theorem restrSeq_shortExact (hi : IsFiniteClosed i) (hinj : Function.Injective i) :
    (restrSeq i M).ShortExact := by
  have := epi_restrC i M hi hinj
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel (restrSeq i M)
    (kernelIsKernel (restrC i M))) (inferInstance : Mono (kernel.ι (restrC i M))) this

variable (π : X ⟶ Y)

/-- The pushforward of the restriction sequence along `π`. -/
def pushRestrSeq : ShortComplex (OSh Y) := (restrSeq i M).map (oPush π)

/-- **The pushed restriction sequence is short exact** for finite closed `π`. -/
theorem pushRestrSeq_shortExact (hπ : IsFiniteClosed π) (hi : IsFiniteClosed i) (hinj : Function.Injective i) :
    (pushRestrSeq i M π).ShortExact :=
  shortExact_map_pushforward π hπ (restrSeq_shortExact i M hi hinj)

/-- Its quotient term is the pushforward along `i ≫ π`. -/
lemma pushRestrSeq_X₃ :
    (pushRestrSeq i M π).X₃ =
      (oPush (i ≫ π)).obj ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M) := rfl

end top

section aff

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- **The point map of a finite algebra map is finite closed.** -/
theorem isFiniteClosed_comapHom [Algebra.FiniteType ℂ B] (φ : B →ₐ[ℂ] A) (hfin : (φ : B →+* A).Finite) :
    IsFiniteClosed (comapHom φ) := by
  have : T2Space (AffPt A) := AffPt.isEmbedding_eval.t2Space
  exact IsFiniteClosed.of_t2 (isProperMap_comap φ hfin).isClosedMap (StableAdams.AlgebraicPermutativeCategories.HigherKilling.finite_fibre_comap φ hfin)

/-- The inclusion of the points of `A ⧸ J` is injective. -/
theorem injective_comapHom_quot (J : Ideal A) : Function.Injective (comapHom (Ideal.Quotient.mkₐ ℂ J)) :=
  (AffPt.isClosedEmbedding_comap (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective).1.injective

omit [Algebra ℂ A] in
lemma comapHom_comp {A : Type} [CommRing A] [Algebra ℂ A] {C : Type} [CommRing C] [Algebra ℂ C]
    (β : B →ₐ[ℂ] A) (φ : A →ₐ[ℂ] C) :
    comapHom (φ.comp β) = comapHom φ ≫ comapHom β := rfl

variable (k : Type) [Field k]

end aff

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
