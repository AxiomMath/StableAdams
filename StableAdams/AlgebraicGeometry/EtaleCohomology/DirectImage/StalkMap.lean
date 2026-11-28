/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.Basic
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The stalk comparison map for a direct image

Let `f : X ⟶ Y`, `yb : Spec Ω ⟶ Y` a geometric point (`Ω` separably closed) and
`FibPt f yb = {xb : Spec Ω ⟶ X // xb ≫ f = yb}` the geometric fibre.

* `liftPt xb v`: an étale neighbourhood `(V, v)` of `yb` gives the neighbourhood
  `(V ×_Y X, (v, xb))` of `xb` (`liftPt_map`: compatible with refinements);
* **`stalkMap f xb F`**: `(f_* F)_yb ⟶ F_xb`, characterized on sections by
  `toPresheafFiber_stalkMap`; natural in `F` (`stalkMap_naturality`);
* **`stalkComp f yb F`**: `(f_* F)_yb ⟶ ∏_{xb ∈ FibPt f yb} F_xb`, natural in `F`.

Being an isomorphism for finite `f` is a separate theorem (henselian splitting); nothing is
assumed here.
-/

noncomputable section

universe v' u' u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **The geometric fibre** of `f` over `yb`. -/
abbrev FibPt (yb : Spec (.of Ω) ⟶ Y) : Type u := {xb : Spec (.of Ω) ⟶ X // xb ≫ f = yb}

variable {f} {yb : Spec (.of Ω) ⟶ Y}

/-- The neighbourhood `(V ×_Y X, (v, xb))` of `xb` from a neighbourhood `(V, v)` of `yb`. -/
def liftPt (xb : FibPt f yb) {V : Y.Etale} (v : (Y.pointSmallEtale yb).fiber.obj V) :
    (X.pointSmallEtale xb.1).fiber.obj ((etPull f).obj V) :=
  CategoryTheory.Over.homMk (pullback.lift v.left xb.1 (by
    rw [xb.2]
    exact CategoryTheory.Over.w v)) (pullback.lift_snd _ _ _)

lemma liftPt_map (xb : FibPt f yb) {V V' : Y.Etale} (g : V ⟶ V')
    (v : (Y.pointSmallEtale yb).fiber.obj V) :
    (X.pointSmallEtale xb.1).fiber.map ((etPull f).map g) (liftPt xb v) =
      liftPt xb ((Y.pointSmallEtale yb).fiber.map g v) := by
  apply CategoryTheory.Over.OverMorphism.ext
  apply pullback.hom_ext
  · erw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]
    rfl
  · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

variable (A : Type u') [Category.{v'} A] [HasColimitsOfSize.{u, u} A]

/-- **The stalk comparison map** `(f_* F)_yb ⟶ F_xb`. -/
def stalkMap (xb : FibPt f yb) (F : Sheaf X.smallEtaleTopology A) :
    (Y.pointSmallEtale yb).sheafFiber.obj ((directImage f A).obj F) ⟶
      (X.pointSmallEtale xb.1).sheafFiber.obj F :=
  (Y.pointSmallEtale yb).presheafFiberDesc
    (fun V v => (X.pointSmallEtale xb.1).toPresheafFiber ((etPull f).obj V) (liftPt xb v) F.obj)
    (fun V V' g v => by
      exact (Point.toPresheafFiber_w _ ((etPull f).map g) (liftPt xb v) F.obj).trans
        (congrArg (fun y => (X.pointSmallEtale xb.1).toPresheafFiber _ y F.obj)
          (liftPt_map xb g v)))

@[reassoc]
lemma toPresheafFiber_stalkMap (xb : FibPt f yb) (F : Sheaf X.smallEtaleTopology A) (V : Y.Etale)
    (v : (Y.pointSmallEtale yb).fiber.obj V) :
    (Y.pointSmallEtale yb).toPresheafFiber V v ((directImage f A).obj F).obj ≫ stalkMap A xb F =
      (X.pointSmallEtale xb.1).toPresheafFiber ((etPull f).obj V) (liftPt xb v) F.obj :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

/-- **Naturality of the stalk comparison in the sheaf.** -/
lemma stalkMap_naturality (xb : FibPt f yb) {F G : Sheaf X.smallEtaleTopology A} (φ : F ⟶ G) :
    (Y.pointSmallEtale yb).sheafFiber.map ((directImage f A).map φ) ≫ stalkMap A xb G =
      stalkMap A xb F ≫ (X.pointSmallEtale xb.1).sheafFiber.map φ := by
  apply Point.presheafFiber_hom_ext
  intro V v
  have h1 := Point.toPresheafFiber_naturality_assoc (Y.pointSmallEtale yb)
    ((directImage f A).map φ).hom V v (stalkMap A xb G)
  refine h1.trans ?_
  rw [toPresheafFiber_stalkMap]
  exact ((Point.toPresheafFiber_naturality _ φ.hom _ (liftPt xb v)).symm.trans
    (congrArg (· ≫ (X.pointSmallEtale xb.1).presheafFiber.map φ.hom)
      (toPresheafFiber_stalkMap A xb F V v).symm)).trans (Category.assoc _ _ _)

variable [HasProducts.{u} A]

/-- **The stalk comparison** `(f_* F)_yb ⟶ ∏_{xb ∈ FibPt f yb} F_xb`. -/
def stalkComp (yb : Spec (.of Ω) ⟶ Y) (F : Sheaf X.smallEtaleTopology A) :
    (Y.pointSmallEtale yb).sheafFiber.obj ((directImage f A).obj F) ⟶
      ∏ᶜ fun xb : FibPt f yb => (X.pointSmallEtale xb.1).sheafFiber.obj F :=
  Pi.lift fun xb => stalkMap A xb F

lemma stalkComp_π (F : Sheaf X.smallEtaleTopology A) (xb : FibPt f yb) :
    stalkComp A yb F ≫ Pi.π _ xb = stalkMap A xb F := Pi.lift_comp_π _ _

/-- **Naturality of the stalk comparison.** -/
lemma stalkComp_naturality {F G : Sheaf X.smallEtaleTopology A} (φ : F ⟶ G) :
    (Y.pointSmallEtale yb).sheafFiber.map ((directImage f A).map φ) ≫ stalkComp A yb G =
      stalkComp A yb F ≫ Limits.Pi.map fun xb : FibPt f yb => (X.pointSmallEtale xb.1).sheafFiber.map φ := by
  apply Pi.hom_ext
  intro xb
  rw [Category.assoc, stalkComp_π, Category.assoc, Limits.Pi.map_π, ← Category.assoc, stalkComp_π,
    stalkMap_naturality]

end Constructible

end StableAdams.EtaleHomotopyType
