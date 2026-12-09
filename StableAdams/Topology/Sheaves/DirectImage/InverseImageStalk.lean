/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
public import Mathlib.Topology.Sheaves.Points
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.StalkMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stalks of inverse images of sheaves on spaces

Mathlib's `TopCat.Presheaf.stalk` and the fibre `Point.presheafFiber` of a point of the site
`Opens X` are both colimits over the open neighbourhoods; Mathlib does not yet identify them
(TODO in `Mathlib.Topology.Sheaves.Points`).

* `stalkFiberIso Φ y mk out P : P.stalk y ≅ Φ.presheafFiber.obj P` for any point `Φ` of
  `Opens Y` whose fibre at `V` is inhabited exactly when `y ∈ V`; `germ_stalkFiberIso`;
* `ptPull g x`: the point `Opens.pointGrothendieckTopology x` pulled back along `Opens.map g`;
  `toPresheafFiber_sheafFiberComapIso_top`: Mathlib's `Point.sheafFiberComapIso` on germs;
* `uStalkTop g G x : G_{g x} ⟶ (g^* G)_x`: the stalk at `g x` of the actual unit
  `G ⟶ g_* g^* G` followed by the actual `stalkPushforward`; `germ_uStalkTop`;
* **`isIso_uStalkTop`**: it is an isomorphism (`uStalkTopIso`), natural in `G`
  (`uStalkTop_naturality`).
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology AlgebraicGeometry
  GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace FiniteAnalytic

section bridge

variable {Y : TopCat.{u}} (Φ : Point.{u} (Opens.grothendieckTopology Y)) (y : Y)
  (mk : ∀ V : Opens Y, y ∈ V → Φ.fiber.obj V) (out : ∀ V : Opens Y, Φ.fiber.obj V → y ∈ V)
  (P : TopCat.Presheaf AddCommGrpCat.{u} Y)

/-- The cocone of point-fibre germs over the open neighbourhoods. -/
def fiberCocone : Cocone ((OpenNhds.inclusion y).op ⋙ P) where
  pt := Φ.presheafFiber.obj P
  ι :=
    { app := fun U => Φ.toPresheafFiber U.unop.1 (mk _ U.unop.2) P
      naturality := fun U W i => by
        have h := Φ.toPresheafFiber_w (X := W.unop.1) (Y := U.unop.1) i.unop (mk _ W.unop.2) P
        rw [Subsingleton.elim (Φ.fiber.map i.unop (mk _ W.unop.2)) (mk _ U.unop.2)] at h
        exact h.trans (Category.comp_id _).symm }

/-- Stalk to point fibre. -/
def stalkToFiber : P.stalk y ⟶ Φ.presheafFiber.obj P := colimit.desc _ (fiberCocone Φ y mk P)

@[reassoc]
lemma germ_stalkToFiber (V : Opens Y) (hV : y ∈ V) :
    P.germ V y hV ≫ stalkToFiber Φ y mk P = Φ.toPresheafFiber V (mk V hV) P :=
  colimit.ι_desc _ _

/-- Point fibre to stalk. -/
def fiberToStalk : Φ.presheafFiber.obj P ⟶ P.stalk y :=
  Φ.presheafFiberDesc (fun V e => P.germ V y (out V e)) (fun V _ i e => P.germ_res i y (out V e))

@[reassoc]
lemma toPresheafFiber_fiberToStalk (V : Opens Y) (e : Φ.fiber.obj V) :
    Φ.toPresheafFiber V e P ≫ fiberToStalk Φ y out P = P.germ V y (out V e) :=
  Φ.toPresheafFiber_presheafFiberDesc _ _ _ _

/-- **The stalk is the point fibre.** -/
def stalkFiberIso : P.stalk y ≅ Φ.presheafFiber.obj P where
  hom := stalkToFiber Φ y mk P
  inv := fiberToStalk Φ y out P
  hom_inv_id := TopCat.Presheaf.stalk_hom_ext P fun U hU =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fiberToStalk Φ y out P)
      (germ_stalkToFiber Φ y mk P U hU)).trans ((toPresheafFiber_fiberToStalk Φ y out P U _).trans
        (Category.comp_id _).symm))
  inv_hom_id := Φ.presheafFiber_hom_ext fun V e =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ stalkToFiber Φ y mk P)
      (toPresheafFiber_fiberToStalk Φ y out P V e)).trans ((germ_stalkToFiber Φ y mk P V _).trans
        ((congrArg (fun t => Φ.toPresheafFiber V t P) (Subsingleton.elim _ _)).trans
          (Category.comp_id _).symm)))

@[reassoc]
lemma germ_stalkFiberIso (V : Opens Y) (hV : y ∈ V) :
    P.germ V y hV ≫ (stalkFiberIso Φ y mk out P).hom = Φ.toPresheafFiber V (mk V hV) P :=
  germ_stalkToFiber Φ y mk P V hV

end bridge

variable {X Y : TopCat.{u}} (g : X ⟶ Y)

/-- The standard point of `Opens X` at `x`. -/
abbrev ptX (x : X) : Point.{u} (Opens.grothendieckTopology X) := Opens.pointGrothendieckTopology x

instance initiallySmall_ptPull (x : X) : InitiallySmall.{u} (Opens.map g ⋙ (ptX x).fiber).Elements :=
  initiallySmall_of_essentiallySmall _

/-- The point `x` pulled back along `Opens.map g`. -/
abbrev ptPull (x : X) : Point.{u} (Opens.grothendieckTopology Y) :=
  (ptX x).comap (Opens.map g) (coverPreserving_opens_map g)

/-- **Germ formula** for Mathlib's `sheafFiberComapIso` on the opens of a space. -/
lemma toPresheafFiber_sheafFiberComapIso_top (x : X) (G : OSh Y) (V : Opens Y)
    (v : (ptPull g x).fiber.obj V) :
    (ptPull g x).toPresheafFiber V v G.obj ≫
      ((ptX x).sheafFiberComapIso (Opens.map g) (coverPreserving_opens_map g)
        AddCommGrpCat.{u}).hom.app G =
      ((oAdj g).unit.app G).hom.app (op V) ≫
        (ptX x).toPresheafFiber ((Opens.map g).obj V) v ((oPull g).obj G).obj := by
  let Φ := ptX x
  let Ψ := ptPull g x
  let adj₁ := (oAdj g).comp (Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u}))
  let adj₂ := Ψ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
  let β := Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous (Opens.map g)
    (coverPreserving_opens_map g) AddCommGrpCat.{u}
  let M := (oPull g ⋙ Φ.sheafFiber).obj G
  let k : G ⟶ Ψ.skyscraperSheafFunctor.obj M := adj₁.homEquiv G M (𝟙 _) ≫ β.hom.app M
  have hh : (Φ.sheafFiberComapIso (Opens.map g) (coverPreserving_opens_map g)
      AddCommGrpCat.{u}).hom.app G = (adj₂.homEquiv G M).symm k := by
    have h := Constructible.conjugateEquiv_symm_homEquiv adj₁ adj₂ β.hom G M (𝟙 _)
    rw [Category.comp_id] at h
    exact (Equiv.eq_symm_apply _).mpr h
  have g0 : (adj₂.homEquiv G M).symm k = Ψ.skyscraperPresheafHomEquiv.symm k.hom :=
    Point.skyscraperSheafAdjunction_homEquiv_symm_apply (Φ := Ψ) k
  have g1 := Point.toPresheafFiber_skyscraperPresheafHomEquiv_symm Ψ k.hom V v
  refine (congrArg (_ ≫ ·) hh).trans ((congrArg (_ ≫ ·) g0).trans (g1.trans ?_))
  have g2 : k = (oAdj g).unit.app G ≫ (oPush g).map
      ((Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})).homEquiv _ M (𝟙 _)) := by
    change (oAdj g).homEquiv _ _ ((Φ.skyscraperSheafAdjunction).homEquiv _ _ (𝟙 _)) ≫
      𝟙 _ = _
    rw [Category.comp_id, Adjunction.homEquiv_unit]
    rfl
  rw [g2]
  have g3 := Point.skyscraperSheafAdjunction_homEquiv_apply_hom (Φ := Φ) (𝟙 M)
  have g4 := Point.skyscraperPresheafHomEquiv_app_π Φ (𝟙 M) ((Opens.map g).obj V) v
  exact congrArg (((oAdj g).unit.app G).hom.app (op V) ≫ ·)
    ((congrArg (fun t => t.app (op ((Opens.map g).obj V)) ≫ Pi.π (fun _ => M) v) g3).trans
      (g4.trans (Category.comp_id _)))

/-- **The actual inverse-image stalk map** `G_{g x} ⟶ (g^* G)_x`. -/
def uStalkTop (G : OSh Y) (x : X) :
    TopCat.Presheaf.stalk G.obj (g x) ⟶ TopCat.Presheaf.stalk ((oPull g).obj G).obj x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map ((oAdj g).unit.app G).hom ≫
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} g ((oPull g).obj G).obj x

/-- The germ formula of `uStalkTop`. -/
@[reassoc]
lemma germ_uStalkTop (G : OSh Y) (x : X) (V : Opens Y) (hV : g x ∈ V) :
    TopCat.Presheaf.germ G.obj V (g x) hV ≫ uStalkTop g G x =
      ((oAdj g).unit.app G).hom.app (op V) ≫
        TopCat.Presheaf.germ ((oPull g).obj G).obj ((Opens.map g).obj V) x hV := by
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ V (g x) hV ((oAdj g).unit.app G).hom
  have h2 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} g ((oPull g).obj G).obj V x hV
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))

/-- `uStalkTop` through the point fibres and Mathlib's `sheafFiberComapIso`. -/
lemma uStalkTop_eq (G : OSh Y) (x : X) :
    uStalkTop g G x ≫ (stalkFiberIso (ptX x) x (fun _ h => ⟨⟨h⟩⟩) (fun _ e => e.down.down)
        ((oPull g).obj G).obj).hom =
      (stalkFiberIso (ptPull g x) (g x) (fun _ h => ⟨⟨h⟩⟩) (fun _ e => e.down.down) G.obj).hom ≫
        ((ptX x).sheafFiberComapIso (Opens.map g) (coverPreserving_opens_map g)
          AddCommGrpCat.{u}).hom.app G := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV => ?_
  have a := germ_stalkFiberIso (ptX x) x (fun _ h => ⟨⟨h⟩⟩) (fun _ e => e.down.down)
    ((oPull g).obj G).obj ((Opens.map g).obj V) hV
  have b := germ_stalkFiberIso_assoc (ptPull g x) (g x) (fun _ h => ⟨⟨h⟩⟩)
    (fun _ e => e.down.down) G.obj V hV (((ptX x).sheafFiberComapIso (Opens.map g)
      (coverPreserving_opens_map g) AddCommGrpCat.{u}).hom.app G)
  have c := toPresheafFiber_sheafFiberComapIso_top g x G V ⟨⟨hV⟩⟩
  rw [germ_uStalkTop_assoc]
  exact (congrArg (_ ≫ ·) a).trans (c.symm.trans b.symm)

/-- **The inverse-image stalk map is an isomorphism.** -/
instance isIso_uStalkTop (G : OSh Y) (x : X) : IsIso (uStalkTop g G x) := by
  have h := (Iso.eq_comp_inv _).2 (uStalkTop_eq g G x)
  rw [h]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' (Iso.isIso_hom _)
    (Iso.isIso_hom (((ptX x).sheafFiberComapIso (Opens.map g) (coverPreserving_opens_map g)
      AddCommGrpCat.{u}).app G))) (Iso.isIso_inv _)

/-- The inverse-image stalk isomorphism `G_{g x} ≅ (g^* G)_x`. -/
def uStalkTopIso (G : OSh Y) (x : X) : TopCat.Presheaf.stalk G.obj (g x) ≅ TopCat.Presheaf.stalk ((oPull g).obj G).obj x :=
  asIso (uStalkTop g G x)

/-- **Naturality** of the inverse-image stalk map. -/
@[reassoc]
lemma uStalkTop_naturality {G G' : OSh Y} (φ : G ⟶ G') (x : X) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map φ.hom ≫ uStalkTop g G' x =
      uStalkTop g G x ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((oPull g).map φ).hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV => ?_
  have a := TopCat.Presheaf.stalkFunctor_map_germ_assoc V (g x) hV φ.hom (uStalkTop g G' x)
  have b := germ_uStalkTop g G' x V hV
  have c := germ_uStalkTop_assoc g G x V hV
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((oPull g).map φ).hom)
  have d := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map g).obj V) x hV ((oPull g).map φ).hom
  have e : φ.hom.app (op V) ≫ ((oAdj g).unit.app G').hom.app (op V) =
      ((oAdj g).unit.app G).hom.app (op V) ≫ ((oPull g).map φ).hom.app
        (op ((Opens.map g).obj V)) :=
    congrArg (fun t => t.hom.app (op V)) ((oAdj g).unit.naturality φ)
  exact a.trans ((congrArg (_ ≫ ·) b).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) d.symm).trans c.symm)))))

end FiniteAnalytic

end StableAdams.EtaleHomotopyType
