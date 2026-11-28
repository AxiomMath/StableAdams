module

public import StableAdams.AlgebraicTopology.Picard.PLocal.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.Vertices
import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.EquivalenceEdgeIso
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vertices and equivalences of the actual `p`-local fibre

For the concrete presentation `PicardCore.pres p`, whose fibre over `⟨1⟩` is
`L(SObj CofSp 1, W_{J_p})` (`fibreIso`):

* `vtx p A`: the vertex of the actual fibre given by a labelled family `A` of cofibrant spectra over `⟨1⟩`
  (the localized vertex `ℓ A` through the strict fibre `fibreIso`);
* **`vtx_surjective`**: every vertex of the actual fibre is of this form;
* **`eqRel_vtx_iso`**: an equivalence between `vtx A` and `vtx B` in the actual fibre gives an isomorphism of `A` and
  `B` in the ordinary localization `(W_{J_p})⁻¹ (SObj CofSp 1)` (`iso_of_equivEdge`);
* `fibLoc`, `fibLocIso`: the functor from the ordinary localization of labelled families over `⟨1⟩`
  to `(W_{J_p})⁻¹ CofSp` induced by the fibre tensor `fib1`, with `fibLoc [A] ≅ [fib1 A]`.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet QCat

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

variable (p : ℕ)

/-- The relative category of labelled families over `⟨1⟩`. -/
abbrev W1 : MorphismProperty (SObj CofSp 1) := WSD (n := 1) (WCW (WJp p))

/-- **The vertex of the actual fibre given by a labelled family.** -/
def vtx (A : SObj CofSp 1) : (fibre p) _⦋0⦌ :=
  (fibreIso p).inv.app _ ((ell (W1 p)).app (op ⦋0⦌) (ComposableArrows.mk₀ A))

theorem vtx_surjective : Function.Surjective (vtx p) := by
  intro x
  obtain ⟨A, hA⟩ := ell_vtx_surj (W1 p) ((fibreIso p).hom.app _ x)
  refine ⟨A, ?_⟩
  rw [vtx, hA]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (fibreIso p).hom_inv_id _) x

/-- **Equivalences of the actual fibre are isomorphisms of the ordinary localization.** -/
theorem eqRel_vtx_iso (A B : SObj CofSp 1) :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    CTest.EqRel (fibre p) (vtx p A) (vtx p B) → Nonempty ((W1 p).Q.obj A ≅ (W1 p).Q.obj B) := by
  intro h
  letI := (pres_monoidal p).1.1
  letI : (fibre p).Quasicategory := by
    rw [fibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
  have h2 := CTest.eqRel_map (fibreIso p).hom h
  have ea : (fibreIso p).hom.app _ (vtx p A) = (ell (W1 p)).app (op ⦋0⦌) (ComposableArrows.mk₀ A) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibreIso p).inv_hom_id _) _
  have eb : (fibreIso p).hom.app _ (vtx p B) = (ell (W1 p)).app (op ⦋0⦌) (ComposableArrows.mk₀ B) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibreIso p).inv_hom_id _) _
  rw [ea, eb] at h2
  obtain ⟨e, he⟩ := h2
  exact iso_of_equivEdge (W1 p) e he

/-- The ordinary localization of labelled families to that of cofibrant spectra, through the fibre tensor. -/
def fibLoc : (W1 p).Localization ⥤ (WCW (WJp p)).Localization :=
  Localization.lift (fib1 (C := CofSp) ⋙ (WCW (WJp p)).Q)
    (fun _ _ f hf => Localization.inverts (WCW (WJp p)).Q (WCW (WJp p)) _ (fib1_rel (WCW (WJp p)) f hf))
    (W1 p).Q

def fibLocIso (A : SObj CofSp 1) : (fibLoc p).obj ((W1 p).Q.obj A) ≅ (WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj A) :=
  (Localization.fac _ _ (W1 p).Q).app A

end StableAdams.AlgebraicPermutativeCategories.PicardCore
