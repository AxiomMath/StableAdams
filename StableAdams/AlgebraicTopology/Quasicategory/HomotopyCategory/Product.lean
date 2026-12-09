module

public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CoreProduct
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibrationPrism
import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `h₂` of a product of quasicategories

For a family `F : I → SSet` of quasicategories, the product `∏ᶜ F` is a quasicategory
(`StableAdams.PicardGammaSpace.CoreProducts.pi_quasicategory`), its simplices are tuples (`pi_simplex_ext`,
`piSimplex`), and on `h₂`:

* **`pi_hom_ext`**: two morphisms of `h₂(∏ᶜ F)` with the same images under every projection are
  equal (a tuple of witnessing triangles is a witnessing triangle);
* **`pi_hom_exists`**: every family of morphisms of the factors is the image of one morphism;
* **`piIso`**: a family of isomorphisms of the factors gives an isomorphism of `h₂(∏ᶜ F)`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat

attribute [local instance] StableAdams.PicardGammaSpace.CoreProducts.pi_quasicategory

section Pi

variable {I : Type} (F : I → SSet.{u})

lemma pi_simplex_ext {n : ℕ} (a b : (∏ᶜ F : SSet.{u}) _⦋n⦌)
    (h : ∀ i, (Pi.π F i).app _ a = (Pi.π F i).app _ b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply Pi.hom_ext
  intro i
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h i]

/-- The simplex of `∏ᶜ F` with prescribed coordinates. -/
def piSimplex {n : ℕ} (s : ∀ i, (F i) _⦋n⦌) : (∏ᶜ F : SSet.{u}) _⦋n⦌ :=
  SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (s i))

lemma piSimplex_π {n : ℕ} (s : ∀ i, (F i) _⦋n⦌) (i : I) : (Pi.π F i).app _ (piSimplex F s) = s i := by
  unfold piSimplex
  rw [← ye_comp_app, Pi.lift_comp_π, Equiv.apply_symm_apply]

variable [∀ i, (F i).Quasicategory]

/-- The vertex `mk y` of `h₂(∏ᶜ F)`. -/
abbrev pv (y : (∏ᶜ F : SSet.{u}) _⦋0⦌) : h2 (∏ᶜ F : SSet.{u}) := Truncated.HomotopyCategory₂.mk y

/-- A tuple of edges `π_i y → π_i y'` is an edge `y → y'`. -/
def piEdge {y y' : (∏ᶜ F : SSet.{u}) _⦋0⦌}
    (e : ∀ i, (F i).Edge ((Pi.π F i).app _ y) ((Pi.π F i).app _ y')) : (∏ᶜ F : SSet.{u}).Edge y y' :=
  SSet.Edge.mk (piSimplex F fun i => (e i).edge)
    (pi_simplex_ext F _ _ fun i => by rw [← map_δ, piSimplex_π, (e i).src_eq])
    (pi_simplex_ext F _ _ fun i => by rw [← map_δ, piSimplex_π, (e i).tgt_eq])

lemma piEdge_map {y y' : (∏ᶜ F : SSet.{u}) _⦋0⦌}
    (e : ∀ i, (F i).Edge ((Pi.π F i).app _ y) ((Pi.π F i).app _ y')) (i : I) :
    (hMap (Pi.π F i)).map (cls (piEdge F e)) = cls (e i) := by
  rw [hMap_cls]
  congr 1
  ext
  exact piSimplex_π F _ i

/-- **Joint faithfulness of the projections on `h₂`.** -/
theorem pi_hom_ext {y y' : (∏ᶜ F : SSet.{u}) _⦋0⦌} (φ ψ : pv F y ⟶ pv F y')
    (h : ∀ i, (hMap (Pi.π F i)).map φ = (hMap (Pi.π F i)).map ψ) : φ = ψ := by
  obtain ⟨f, rfl⟩ := cls_surjective φ
  obtain ⟨g, rfl⟩ := cls_surjective ψ
  have ht : ∀ i, Nonempty (Tri (F i) (f.map (Pi.π F i)) (SSet.Edge.id _) (g.map (Pi.π F i))) := fun i =>
    (cls_eq_iff _ _).1 (h i)
  let t := fun i => (ht i).some
  have hfg : ∀ i, (F i).δ 1 (t i).simplex = (Pi.π F i).app _ g.edge := fun i => (t i).d₁
  refine (cls_eq_iff f g).2 ⟨SSet.Edge.CompStruct.mk (piSimplex F fun i => (t i).simplex) ?_ ?_ ?_⟩
  · exact pi_simplex_ext F _ _ fun i => by rw [← map_δ, piSimplex_π, (t i).d₂]; rfl
  · refine pi_simplex_ext F _ _ fun i => ?_
    rw [← map_δ, piSimplex_π, (t i).d₀, SSet.Edge.id_edge, SSet.Edge.id_edge]
    exact (NatTrans.naturality_apply (Pi.π F i) (SimplexCategory.σ (0 : Fin 1)).op y').symm
  · exact pi_simplex_ext F _ _ fun i => by rw [← map_δ, piSimplex_π, (t i).d₁]; rfl

/-- **Every family of morphisms of the factors lifts.** -/
theorem pi_hom_exists {y y' : (∏ᶜ F : SSet.{u}) _⦋0⦌}
    (β : ∀ i, (hMap (Pi.π F i)).obj (pv F y) ⟶ (hMap (Pi.π F i)).obj (pv F y')) :
    ∃ φ : pv F y ⟶ pv F y', ∀ i, (hMap (Pi.π F i)).map φ = β i := by
  choose e he using fun i => cls_surjective (x := (Pi.π F i).app _ y) (y := (Pi.π F i).app _ y') (β i)
  exact ⟨cls (piEdge F e), fun i => (piEdge_map F e i).trans (he i)⟩

/-- **Isomorphisms of the factors give an isomorphism of the product.** -/
theorem pi_iso {y y' : (∏ᶜ F : SSet.{u}) _⦋0⦌}
    (β : ∀ i, (hMap (Pi.π F i)).obj (pv F y) ≅ (hMap (Pi.π F i)).obj (pv F y')) :
    Nonempty (pv F y ≅ pv F y') := by
  obtain ⟨φ, hφ⟩ := pi_hom_exists F fun i => (β i).hom
  obtain ⟨ψ, hψ⟩ := pi_hom_exists F fun i => (β i).inv
  refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
  · apply pi_hom_ext
    intro i
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, hφ, hψ, Iso.hom_inv_id]
  · apply pi_hom_ext
    intro i
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, hφ, hψ, Iso.inv_hom_id]

end Pi

end StableAdams.PicardFundamentalGroup
