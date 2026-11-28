module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section

open CategoryTheory Simplicial

universe u v


noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem mappedNerveComp {C : Type u} [Category.{v} C] {K : SSet.{max u v}}
    (L : nerve C ⟶ K) {x y z : C} (e : x ⟶ y) (f : y ⟶ z) (t : x ⟶ z)
    (h : e ≫ f = t) :
    Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk e).map L)
      ((nerve.edgeMk f).map L) ((nerve.edgeMk t).map L)) := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff e f t).2 h
  exact ⟨s.map L⟩

theorem mappedNerveParallelRectangles {C : Type u} [Category.{v} C] {K : SSet.{max u v}}
    (L : nerve C ⟶ K) {x y x' y' : C}
    (e₀ e₁ : x ⟶ y) (f₀ f₁ : x' ⟶ y')
    (r : x ⟶ x') (s : y ⟶ y')
    (h₀ : e₀ ≫ s = r ≫ f₀) (h₁ : e₁ ≫ s = r ≫ f₁) :
    ∃ (d₀ d₁ : K.Edge (L.app _ (nerveEquiv.symm x)) (L.app _ (nerveEquiv.symm y'))),
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk e₀).map L) ((nerve.edgeMk s).map L) d₀) ∧
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk r).map L) ((nerve.edgeMk f₀).map L) d₀) ∧
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk e₁).map L) ((nerve.edgeMk s).map L) d₁) ∧
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk r).map L) ((nerve.edgeMk f₁).map L) d₁) := by
  exact ⟨(nerve.edgeMk (e₀ ≫ s)).map L, (nerve.edgeMk (e₁ ≫ s)).map L,
    mappedNerveComp L e₀ s _ rfl, mappedNerveComp L r f₀ _ h₀.symm,
    mappedNerveComp L e₁ s _ rfl, mappedNerveComp L r f₁ _ h₁.symm⟩

end StableAdams.EvenPicardSpectrum.MayRectification
