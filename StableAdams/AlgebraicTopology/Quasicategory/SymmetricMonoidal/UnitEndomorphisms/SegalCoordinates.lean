module

public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CoreProduct
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.CategoricalEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.Product
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Segal coordinates on `h₂` of the fibres

Let `T : CoCart.SegalTransport p n` be Segal transport data whose coordinate tuple
`Pi.lift T.t : F_⟨n⟩ → ∏_{i<n} F_⟨1⟩` is a categorical equivalence (the presentation condition of
`CoCart.IsSymMonPresentation`). Then on `h₂`:

* **`segal_iso`**: vertices of `F_⟨n⟩` whose coordinates are pairwise isomorphic are isomorphic;
* for `n = 0` (`segal_zero_iso`): any two vertices of `F_⟨0⟩` are isomorphic.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat

attribute [local instance] StableAdams.PicardGammaSpace.CoreProducts.pi_quasicategory

section Segal

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) {n : ℕ}
  [(CoCart.fib p (CoCart.vtx n) : SSet.{u}).Quasicategory]
  [(CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory]
  (T : CoCart.SegalTransport p n)

/-- The vertex `mk w` of `h₂F_⟨n⟩`. -/
abbrev fv (s : CoCart.NFin.{u} _⦋0⦌) [(CoCart.fib p s : SSet.{u}).Quasicategory]
    (w : (CoCart.fib p s : SSet.{u}) _⦋0⦌) : h2 (CoCart.fib p s : SSet.{u}) :=
  Truncated.HomotopyCategory₂.mk w

lemma segal_coord_obj (w : (CoCart.fib p (CoCart.vtx n) : SSet.{u}) _⦋0⦌) (i : Fin n) :
    (hMap (Pi.π (fun _ : Fin n => (CoCart.fib p (CoCart.vtx 1) : SSet.{u})) i)).obj
        ((hMap (Pi.lift T.t)).obj (fv p _ w)) = fv p _ ((T.t i).app _ w) :=
  congrArg Truncated.HomotopyCategory₂.mk (congrArg (fun m => m.app _ w) (Pi.lift_comp_π T.t i))

variable (hT : JInv.IsCatEquivJ
  (Pi.lift T.t : (CoCart.fib p (CoCart.vtx n) : SSet.{u}) ⟶ ∏ᶜ fun _ : Fin n => (CoCart.fib p (CoCart.vtx 1) : SSet.{u})))

include hT in
/-- **Vertices with isomorphic Segal coordinates are isomorphic.** -/
theorem segal_iso {w w' : (CoCart.fib p (CoCart.vtx n) : SSet.{u}) _⦋0⦌}
    (β : ∀ i, fv p _ ((T.t i).app _ w) ≅ fv p _ ((T.t i).app _ w')) : Nonempty (fv p _ w ≅ fv p _ w') := by
  have := h2_isEquivalence _ hT
  obtain ⟨γ⟩ := pi_iso (fun _ : Fin n => (CoCart.fib p (CoCart.vtx 1) : SSet.{u}))
    (y := (Pi.lift T.t).app _ w) (y' := (Pi.lift T.t).app _ w') fun i =>
      eqToIso (segal_coord_obj p T w i) ≪≫ β i ≪≫ eqToIso (segal_coord_obj p T w' i).symm
  exact ⟨(hMap (Pi.lift T.t)).preimageIso γ⟩

end Segal

section Zero

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})
  [(CoCart.fib p (CoCart.vtx 0) : SSet.{u}).Quasicategory]
  [(CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory]
  (T : CoCart.SegalTransport p 0)
  (hT : JInv.IsCatEquivJ
    (Pi.lift T.t : (CoCart.fib p (CoCart.vtx 0) : SSet.{u}) ⟶ ∏ᶜ fun _ : Fin 0 => (CoCart.fib p (CoCart.vtx 1) : SSet.{u})))

include hT in
/-- **Any two vertices of `F_⟨0⟩` are isomorphic in `h₂`.** -/
theorem segal_zero_iso (c c' : (CoCart.fib p (CoCart.vtx 0) : SSet.{u}) _⦋0⦌) :
    Nonempty (fv p _ c ≅ fv p _ c') :=
  segal_iso p T hT fun i => Fin.elim0 i

end Zero

end StableAdams.PicardFundamentalGroup
