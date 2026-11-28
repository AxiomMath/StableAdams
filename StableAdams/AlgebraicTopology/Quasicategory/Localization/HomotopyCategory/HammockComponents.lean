module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Components
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hammock components as components of the hammock simplicial category

For a relative category `(C, W)` (generic):

* `lam0`, **`lam : Pi0 W ⥤ π₀ H(C, W)`**: the ReducedFreeAlgebraMonad component category `π₀H(C, W)` (vertices modulo edges, a
  quotient of the ordinary category `H(C, W)_0`) maps to the component category `Pi0Cat` of the
  hammock simplicial category, `[u] ↦ [u]`;
* `lam_map_cls`, `lam_faithful`, `lam_full`: it is fully faithful (the edge relation of
  ReducedFreeAlgebraMonad is the edge relation of the hom simplicial sets).
-/

open CategoryTheory Simplicial Opposite

noncomputable section

universe v w

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SimpComp StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

variable {C : Type (max w v)} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]

/-- The vertex functor `H(C, W)_0 ⥤ π₀ H(C, W)`. -/
def lam0 : HCat W ⥤ Pi0Cat (HCat W) where
  obj X := X
  map {X Y} u := SSet.π₀.mk (X := hom W X Y) u
  map_id _ := rfl
  map_comp _ _ := rfl

lemma lam0_rel (X Y : HCat W) (u u' : X ⟶ Y) (h : pi0Rel W u u') : (lam0 W).map u = (lam0 W).map u' := by
  induction h with
  | rel a b hab =>
    obtain ⟨E, h0, h1⟩ := hab
    exact SSet.π₀.sound (SSet.Edge.mk (X := hom W X Y) E h0 h1)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Hammock components into the component category of `H(C, W)`.** -/
def lam : Pi0 W ⥤ Pi0Cat (HCat W) := CategoryTheory.Quotient.lift (pi0Rel W) (lam0 W) (lam0_rel W)

lemma lam_map_cls {X Y : C} (u : RWord W 0 X Y) :
    (lam W).map (cls u) = SSet.π₀.mk (X := hom W X Y) u := rfl

lemma lam_faithful : (lam W).Faithful := by
  refine ⟨fun {a b} f g e => ?_⟩
  obtain ⟨X⟩ := a
  obtain ⟨Y⟩ := b
  obtain ⟨u, rfl⟩ := (CategoryTheory.Quotient.full_functor (pi0Rel W)).map_surjective f
  obtain ⟨u', rfl⟩ := (CategoryTheory.Quotient.full_functor (pi0Rel W)).map_surjective g
  have h := (SSet.π₀.mk_eq_mk_iff _ _).1 e
  refine CategoryTheory.Quotient.sound _ ?_
  exact eqvGen_map id (fun x y hxy => by
    obtain ⟨E⟩ := hxy
    exact ⟨E.edge, E.src_eq, E.tgt_eq⟩) h

lemma lam_full : (lam W).Full := by
  refine ⟨fun {a b} g => ?_⟩
  obtain ⟨X⟩ := a
  obtain ⟨Y⟩ := b
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective g
  exact ⟨(CategoryTheory.Quotient.functor (pi0Rel W)).map (X := X) (Y := Y) (show RWord W 0 X Y from u), rfl⟩

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
