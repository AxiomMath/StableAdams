/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Stalks of inverse images on small étale sites

For `f : X ⟶ Y` and a geometric point `xb : Spec Ω ⟶ X` (`Ω` separably closed):

* `fibIso f xb`: the natural bijection `Hom_X(xb, V ×_Y X) ≃ Hom_Y(xb ≫ f, V)` of fibre functors,
  `etPull f ⋙ (point xb).fiber ≅ (point (xb ≫ f)).fiber`;
* `initiallySmall_comap`: the induced equivalence of categories of elements gives
  `InitiallySmall` for the comap point;
* `comapIso`: the comap of the point `xb` along `etPull f` is the point `xb ≫ f`;
* **`pullbackStalkIso`**: `(f^* G)_{xb} ≅ G_{f ∘ xb}`, natural in `G`, where `f^*` is the left
  adjoint of `f_* = directImage f` (Mathlib's `sheafFiberComapIso`).

For an open immersion `j` or a closed immersion `i` this is the stalk formula for `j^*`, `i^*`.
-/

noncomputable section

universe w v' u' u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (xb : Spec (.of Ω) ⟶ X)

/-- From a neighbourhood of `xb` in `V ×_Y X` to a neighbourhood of `xb ≫ f` in `V`. -/
def fibProj (V : Y.Etale) (w : (X.pointSmallEtale xb).fiber.obj ((etPull f).obj V)) :
    (Y.pointSmallEtale (xb ≫ f)).fiber.obj V :=
  CategoryTheory.Over.homMk (w.left ≫ pullback.fst V.hom f) (by
    change (w.left ≫ pullback.fst V.hom f) ≫ V.hom = xb ≫ f
    exact (Category.assoc _ _ _).trans ((congrArg (w.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (CategoryTheory.Over.w w)))))

/-- From a neighbourhood of `xb ≫ f` in `V` to one of `xb` in `V ×_Y X`. -/
def fibLift (V : Y.Etale) (v : (Y.pointSmallEtale (xb ≫ f)).fiber.obj V) :
    (X.pointSmallEtale xb).fiber.obj ((etPull f).obj V) :=
  CategoryTheory.Over.homMk (pullback.lift v.left xb (CategoryTheory.Over.w v))
    (pullback.lift_snd _ _ _)

lemma fibProj_fibLift (V : Y.Etale) (v : (Y.pointSmallEtale (xb ≫ f)).fiber.obj V) :
    fibProj f xb V (fibLift f xb V v) = v := by
  apply CategoryTheory.Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

lemma fibLift_fibProj (V : Y.Etale) (w : (X.pointSmallEtale xb).fiber.obj ((etPull f).obj V)) :
    fibLift f xb V (fibProj f xb V w) = w := by
  apply CategoryTheory.Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans (CategoryTheory.Over.w w).symm

/-- **The fibre functors**: `etPull f ⋙ (point xb).fiber ≅ (point (xb ≫ f)).fiber`. -/
def fibIso : etPull f ⋙ (X.pointSmallEtale xb).fiber ≅ (Y.pointSmallEtale (xb ≫ f)).fiber :=
  NatIso.ofComponents
    (fun V => Equiv.toIso ⟨fibProj f xb V, fibLift f xb V, fibLift_fibProj f xb V,
      fibProj_fibLift f xb V⟩)
    (fun {V V'} g => by
      ext w
      apply CategoryTheory.Over.OverMorphism.ext
      change (w.left ≫ pullback.lift (pullback.fst V.hom f ≫ g.left) (pullback.snd V.hom f) _) ≫
          pullback.fst V'.hom f = (w.left ≫ pullback.fst V.hom f) ≫ g.left
      simp only [Category.assoc]
      exact congrArg (w.left ≫ ·) (pullback.lift_fst _ _ _))

instance initiallySmall_comap :
    InitiallySmall.{u} (etPull f ⋙ (X.pointSmallEtale xb).fiber).Elements := by
  have h₁ : InitiallySmall.{u} (Functor.elementsFunctor.obj (Y.pointSmallEtale (xb ≫ f)).fiber) :=
    (Y.pointSmallEtale (xb ≫ f)).initiallySmall
  let e := Cat.equivOfIso (Functor.elementsFunctor.mapIso (fibIso f xb).symm)
  have h₂ : e.functor.Initial := Functor.initial_of_adjunction e.toAdjunction
  exact @initiallySmall_of_initial_of_initiallySmall _ _ _ _ h₁ e.functor h₂

/-- **The comap of the point `xb` along base change is the point `xb ≫ f`.** -/
def comapIso :
    (X.pointSmallEtale xb).comap (etPull f) (coverPreserving_etPull f) ≅ Y.pointSmallEtale (xb ≫ f) where
  hom := ⟨(fibIso f xb).inv⟩
  inv := ⟨(fibIso f xb).hom⟩
  hom_inv_id := Point.hom_ext (fibIso f xb).hom_inv_id
  inv_hom_id := Point.hom_ext (fibIso f xb).inv_hom_id

variable (A : Type u') [Category.{v'} A] [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
  [(directImage f A).IsRightAdjoint]

/-- An isomorphism of points induces an isomorphism of sheaf fibre functors. -/
def sheafFiberIsoOfIso {C : Type*} [Category C] {J : GrothendieckTopology C} {Φ₁ Φ₂ : Point.{u} J}
    (e : Φ₁ ≅ Φ₂) : Φ₁.sheafFiber (A := A) ≅ Φ₂.sheafFiber (A := A) where
  hom := e.inv.sheafFiber
  inv := e.hom.sheafFiber
  hom_inv_id := by rw [← Point.Hom.sheafFiber_comp, e.hom_inv_id, Point.Hom.sheafFiber_id]
  inv_hom_id := by rw [← Point.Hom.sheafFiber_comp, e.inv_hom_id, Point.Hom.sheafFiber_id]

/-- **Stalks of inverse images**: `(f^* G)_{xb} ≅ G_{f ∘ xb}`, naturally in `G`. -/
def pullbackStalkIso :
    (Y.pointSmallEtale (xb ≫ f)).sheafFiber (A := A) ≅
      (etPull f).sheafPullback A Y.smallEtaleTopology X.smallEtaleTopology ⋙
        (X.pointSmallEtale xb).sheafFiber :=
  (sheafFiberIsoOfIso A (comapIso f xb)).symm ≪≫
    (X.pointSmallEtale xb).sheafFiberComapIso (etPull f) (coverPreserving_etPull f) A

end Constructible

end StableAdams.EtaleHomotopyType
