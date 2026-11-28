/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.StalkMap

@[expose] public section

/-!
# A cofinality criterion for the stalk comparison of a direct image

For `f : X ⟶ Y` and a geometric point `x̄` of `X` over `ȳ = f ∘ x̄`, base change gives a functor
between the categories of étale neighbourhoods (`nbhdPull xb`):
`(W, w) ↦ (W ×_Y X, (w, x̄))`.

* **`isIso_stalkMap_of_initial`**: if `nbhdPull xb` is initial, then the stalk comparison
  `stalkMap : (f_* F)_ȳ ⟶ F_x̄` is an isomorphism for every sheaf `F`, with any
  coefficients. The source stalk is the colimit of `F` along the opposite of this functor.
* **`isIso_stalkMap_of_exists`**: the same, under the two concrete conditions on neighbourhoods
  (Mathlib's `Functor.initial_of_exists_of_isCofiltered`). These are
  (1) every étale neighbourhood `(V, v)` of `x̄` receives a map from some `W ×_Y X`;
  (2) two such maps agreeing on points become equal after refining `W`.

For a closed immersion `i`, condition (1) is the lifting of étale neighbourhoods along `i`
(ring form: `exists_localization_lift`), and (2) is the shrinking of an equalizer.
-/

noncomputable section

universe v' u' u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {yb : Spec (.of Ω) ⟶ Y}

/-- **Base change of étale neighbourhoods** `(W, w) ↦ (W ×_Y X, (w, x̄))`. -/
def nbhdPull (xb : FibPt f yb) :
    (Y.pointSmallEtale yb).fiber.Elements ⥤ (X.pointSmallEtale xb.1).fiber.Elements where
  obj c := Functor.elementsMk _ ((etPull f).obj c.1) (liftPt xb c.2)
  map {c _} g := Functor.Elements.homMk ((etPull f).map g.1)
    ((liftPt_map xb g.1 c.2).trans (congrArg (liftPt xb) g.2))
  map_id c := Functor.Elements.hom_ext ((etPull f).map_id c.1)
  map_comp g h := Functor.Elements.hom_ext ((etPull f).map_comp g.1 h.1)

variable (A : Type u') [Category.{v'} A] [HasColimitsOfSize.{u, u} A]

/-- **Cofinality criterion**: if base change of neighbourhoods is initial, the stalk comparison
`(f_* F)_ȳ ⟶ F_x̄` is an isomorphism. -/
theorem isIso_stalkMap_of_initial (xb : FibPt f yb) [(nbhdPull xb).Initial]
    (F : Sheaf X.smallEtaleTopology A) : IsIso (stalkMap A xb F) := by
  let G := (CategoryOfElements.π (X.pointSmallEtale xb.1).fiber).op ⋙ F.obj
  let e := Functor.Final.colimitIso (nbhdPull xb).op G
  have h : stalkMap A xb F = e.hom := by
    apply Point.presheafFiber_hom_ext
    intro V v
    exact (toPresheafFiber_stalkMap A xb F V v).trans
      (Functor.Final.ι_colimitIso_hom (nbhdPull xb).op G (op (Functor.elementsMk _ V v))).symm
  rw [h]
  exact e.isIso_hom

/-- **Concrete cofinality criterion** in terms of étale neighbourhoods. -/
theorem isIso_stalkMap_of_exists (xb : FibPt f yb)
    (h₁ : ∀ (V : X.Etale) (v : (X.pointSmallEtale xb.1).fiber.obj V),
      ∃ (W : Y.Etale) (w : (Y.pointSmallEtale yb).fiber.obj W) (g : (etPull f).obj W ⟶ V),
        (X.pointSmallEtale xb.1).fiber.map g (liftPt xb w) = v)
    (h₂ : ∀ (W : Y.Etale) (w : (Y.pointSmallEtale yb).fiber.obj W) (V : X.Etale)
      (g g' : (etPull f).obj W ⟶ V),
        (X.pointSmallEtale xb.1).fiber.map g (liftPt xb w) =
          (X.pointSmallEtale xb.1).fiber.map g' (liftPt xb w) →
        ∃ (W' : Y.Etale) (w' : (Y.pointSmallEtale yb).fiber.obj W') (t : W' ⟶ W),
          (Y.pointSmallEtale yb).fiber.map t w' = w ∧
            (etPull f).map t ≫ g = (etPull f).map t ≫ g')
    (F : Sheaf X.smallEtaleTopology A) : IsIso (stalkMap A xb F) := by
  have : (nbhdPull xb).Initial := by
    refine Functor.initial_of_exists_of_isCofiltered _ (fun d => ?_) (fun {d c} s s' => ?_)
    · obtain ⟨W, w, g, hg⟩ := h₁ d.1 d.2
      exact ⟨Functor.elementsMk _ W w, ⟨Functor.Elements.homMk g hg⟩⟩
    · obtain ⟨W', w', t, ht, he⟩ := h₂ c.1 c.2 d.1 s.1 s'.1 (s.2.trans s'.2.symm)
      exact ⟨Functor.elementsMk _ W' w', Functor.Elements.homMk t ht, Functor.Elements.hom_ext he⟩
  exact isIso_stalkMap_of_initial A xb F

end Constructible

end StableAdams.EtaleHomotopyType
