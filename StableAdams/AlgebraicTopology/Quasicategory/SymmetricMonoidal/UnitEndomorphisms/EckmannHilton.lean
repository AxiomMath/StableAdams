module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.BaseTriangleFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Edges of the total space from isomorphisms in `h₂` of a fibre

Let `p : E → N(Fin_*)` be an inner fibration from a quasicategory. `edge_of_fibIso`: an isomorphism
between two vertices `x`, `y` of the fibre of `p` over a vertex `s`, in the homotopy category `h₂`
of that fibre, gives an edge `x → y` of `E` over the degenerate edge at `s` which is
`p`-coCartesian.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice

/-! ### Edges from isomorphisms of a fibre -/

section EH

variable {E : SSet.{u}} [E.Quasicategory] (p : E ⟶ CoCart.NFin.{u}) [InnerFibration p]
  (hp : CoCart.IsCoCartesianFibration p)
  [(CoCart.fib p (CoCart.vtx 0) : SSet.{u}).Quasicategory]
  [(CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory]
  [(CoCart.fib p (CoCart.vtx 2) : SSet.{u}).Quasicategory]
  (T₂ : CoCart.SegalTransport p 2)
  (hT₂ : JInv.IsCatEquivJ (Pi.lift T₂.t : (CoCart.fib p (CoCart.vtx 2) : SSet.{u}) ⟶
    ∏ᶜ fun _ : Fin 2 => (CoCart.fib p (CoCart.vtx 1) : SSet.{u})))
  (T₀ : CoCart.SegalTransport p 0)
  (hT₀ : JInv.IsCatEquivJ (Pi.lift T₀.t : (CoCart.fib p (CoCart.vtx 0) : SSet.{u}) ⟶
    ∏ᶜ fun _ : Fin 0 => (CoCart.fib p (CoCart.vtx 1) : SSet.{u})))

omit [(CoCart.fib p (CoCart.vtx 0) : SSet.{u}).Quasicategory] [(CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory]
  [(CoCart.fib p (CoCart.vtx 2) : SSet.{u}).Quasicategory] in
/-- An actual edge of `E` from a class iso in `h₂` of a fibre, with its inverse and both identities. -/
lemma edge_of_fibIso (s : CoCart.NFin.{u} _⦋0⦌) [(CoCart.fib p s : SSet.{u}).Quasicategory]
    {x y : (CoCart.fib p s : SSet.{u}) _⦋0⦌}
    (γ : (Truncated.HomotopyCategory₂.mk x : h2 (CoCart.fib p s : SSet.{u})) ≅ Truncated.HomotopyCategory₂.mk y) :
    ∃ ζ : E.Edge x.1 y.1, p.app _ ζ.edge = CoCart.NFin.σ 0 s ∧
      IsCoCartesian p (SSet.yonedaEquiv.symm ζ.edge) := by
  obtain ⟨e₁, he₁⟩ := cls_surjective γ.hom
  obtain ⟨e₂, he₂⟩ := cls_surjective γ.inv
  refine ⟨e₁.map (fibι p s), fib_edge p s x y e₁, ?_⟩
  apply isCoCartesian_of_cls_iso p _ (e₂.map (fibι p s))
  · change (hMap (fibι p s)).map (cls e₁) ≫ (hMap (fibι p s)).map (cls e₂) = 𝟙 _
    rw [he₁, he₂, ← Functor.map_comp, γ.hom_inv_id, CategoryTheory.Functor.map_id]
  · change (hMap (fibι p s)).map (cls e₂) ≫ (hMap (fibι p s)).map (cls e₁) = 𝟙 _
    rw [he₁, he₂, ← Functor.map_comp, γ.inv_hom_id, CategoryTheory.Functor.map_id]

end EH

end StableAdams.PicardFundamentalGroup
