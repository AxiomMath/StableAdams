module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Unit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level `n` of `r_Z : Z ⟶ F_𝕊(F_1C, Z)` is the adjoint structure map

* `evCast h W : W_a ≅ W_b` for `h : a = b`; `wIso n : F_{0+n}S⁰ ≅ F_nS⁰` (the comparison
  `lamWB 0 n` followed by `F₀S⁰ ∧ F_nS⁰ ≅ 𝕊 ∧ F_nS⁰ ≅ F_nS⁰`).
* `iota n W : Map(F_nS⁰, W) ≅ W_n`, through `wIso n`, the enriched free adjunction
  `phiG (0+n) S⁰`, the unit identification and `evCast`; natural in `W` (`iota_natural`).
* `phiB R G hG` (generic): the composition `R [X, [A, Z]] ⟶ R [A ⊗ X, Z]` for a bifunctor `G = mapR R`,
  with its `pre` identity and naturality, used at `G = MapG` through `MapG_eq_mapR`.
* `Lc n Z : (R Z)_n ≅ Map_*(C, Z_{n+1})`: `iota⁻¹`, `phiB ev₀ MapG MapG_eq_mapR`, the comparison `lamWA 0 n` and
  `phiG (0+n+1) C`.
* **`rMap_level`**: `(r_Z)_n ≫ Lc n Z = adjStruct Z n`, from `pre_comp_eq`, the identity
  `lam_whisker 0 n` and `lam_map`. The choice of `iota` through the same `wIso` makes
  the comparison exact; no generator computation of `wIso` is needed.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed Opposite

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open IhomComp

noncomputable section

/- The generic lemmas below elaborate their morphism binders through `CategoryStruct.toQuiver`, the
quiver path carried by the concrete morphisms they are instantiated with; with `catToReflQuiver` the two
paths are reconciled only by unfolding the symmetric-spectrum category instance. -/
attribute [-instance] CategoryTheory.catToReflQuiver

/-- Index cast of a level. -/
def evCast {a b : ℕ} (h : a = b) (W : SymmetricSpectrum) :
    (evSpectrum a).obj W ≅ (evSpectrum b).obj W := eqToIso (by rw [h])

lemma evCast_natural {a b : ℕ} (h : a = b) {W W' : SymmetricSpectrum} (f : W ⟶ W') :
    (evSpectrum a).map f ≫ (evCast h W').hom = (evCast h W).hom ≫ (evSpectrum b).map f := by
  subst h; simp [evCast]

lemma adjStruct_cast {a b : ℕ} (h : a = b) (Z : SymmetricSpectrum) :
    (evCast h Z).inv ≫ adjStruct Z a ≫ Ωs.map (evCast (congrArg (· + 1) h) Z).hom =
      adjStruct Z b := by
  subst h; simp [evCast]

/-- `F_{0+n}S⁰ ≅ F_nS⁰`. -/
def wIso (n : ℕ) : (freeSpectrum (0 + n)).obj (𝟙_ PointedSSet.{0}) ≅ Wa n :=
  (lamWB 0 n).symm ≪≫ whiskerRightIso freeZeroUnitIso (Wa n) ≪≫ λ_ (Wa n)

/-- `Map(F_nS⁰, W) ≅ W_n`. -/
def iota (n : ℕ) (W : SymmetricSpectrum) : (MapG.obj (op (Wa n))).obj W ≅ (evSpectrum n).obj W :=
  (MapG.mapIso (wIso n).op).app W ≪≫ (phiG (0 + n) (𝟙_ PointedSSet.{0})).app W ≪≫
    unitHomIso _ ≪≫ evCast (Nat.zero_add n) W

lemma iota_natural (n : ℕ) {W W' : SymmetricSpectrum} (f : W ⟶ W') :
    (MapG.obj (op (Wa n))).map f ≫ (iota n W').hom = (iota n W).hom ≫ (evSpectrum n).map f := by
  simp only [iota, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.op_hom, Category.assoc]
  have h1 := (MapG.map (wIso n).hom.op).naturality f
  have h2 := (phiG (0 + n) (𝟙_ PointedSSet.{0})).hom.naturality f
  have h3 := unitHomIso_natural ((evSpectrum (0 + n)).map f)
  have h4 := evCast_natural (Nat.zero_add n) f
  simp only [Functor.comp_map] at h2
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((MapG.obj _).map f), h2,
    Category.assoc, ← Category.assoc ((ihom _).map _), h3, Category.assoc, h4]

/-- `F_1C ∧ F_nS⁰ ≅ F_{0+n+1}C` (`lamWA 0 n`), with domain written `F1C ⊗ Wa n`. -/
def lamWA1 (n : ℕ) : F1C ⊗ Wa n ≅ (freeSpectrum (0 + n + 1)).obj PointedSSet.circle :=
  lamWA 0 n (by omega)

/-- The composition isomorphism `R [X, [A, Z]] ⟶ R [A ⊗ X, Z]` for a parametrized mapping
bifunctor (generic). -/
def phiR {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    (R : C ⥤ D) (A X Z : C) :
    ((StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR R).obj (op X)).obj ((ihom A).obj Z) ⟶
      ((StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR R).obj (op (A ⊗ X))).obj Z :=
  R.map (phi A X Z)

instance phiR_isIso {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalClosed C] (R : C ⥤ D) (A X Z : C) : IsIso (phiR R A X Z) :=
  Functor.map_isIso R (phi A X Z)

theorem phi_natural_right {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    (A X : C) {Z Z' : C} (g : Z ⟶ Z') :
    (ihom X).map ((ihom A).map g) ≫ phi A X Z' = phi A X Z ≫ (ihom (A ⊗ X)).map g := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right, uncurry_phi, uncurry_phi]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ihom.ev_naturality, MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality]
  simp only [Category.assoc]

/-- The composition map for a bifunctor equal to a parametrized mapping bifunctor (generic). -/
def phiB {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    (R : C ⥤ D) (G : Cᵒᵖ ⥤ C ⥤ D) (hG : G = StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR R) (A X Z : C) :
    (G.obj (op X)).obj ((ihom A).obj Z) ⟶ (G.obj (op (A ⊗ X))).obj Z := by
  subst hG; exact phiR R A X Z

instance phiB_isIso {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    (R : C ⥤ D) (G : Cᵒᵖ ⥤ C ⥤ D) (hG : G = StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR R) (A X Z : C) :
    IsIso (phiB R G hG A X Z) := by
  subst hG; exact phiR_isIso R A X Z

lemma phiB_pre {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    (R : C ⥤ D) (G : Cᵒᵖ ⥤ C ⥤ D) (hG : G = StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR R) {A X Z : C}
    (φ : Z ⟶ (ihom A).obj Z) (u : A ⊗ X ⟶ X) (H : (ihom X).map φ ≫ phi A X Z = (pre u).app Z) :
    (G.obj (op X)).map φ ≫ phiB R G hG A X Z = (G.map u.op).app Z := by
  subst hG
  change R.map ((ihom X).map φ) ≫ R.map (phi A X Z) = R.map ((pre u).app Z)
  rw [← Functor.map_comp, H]

lemma phiB_natural {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    (R : C ⥤ D) (G : Cᵒᵖ ⥤ C ⥤ D) (hG : G = StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR R) (A X : C)
    {Z Z' : C} (g : Z ⟶ Z') :
    (G.obj (op X)).map ((ihom A).map g) ≫ phiB R G hG A X Z' =
      phiB R G hG A X Z ≫ (G.obj (op (A ⊗ X))).map g := by
  subst hG
  change R.map ((ihom X).map ((ihom A).map g)) ≫ R.map (phi A X Z') =
    R.map (phi A X Z) ≫ R.map ((ihom (A ⊗ X)).map g)
  rw [← Functor.map_comp, ← Functor.map_comp, phi_natural_right]

/-- **The level identification** `(R Z)_n ≅ Map_*(C, Z_{n+1})`. -/
def Lc (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).obj ((ihom F1C).obj Z) ≅ Ωs.obj ((evSpectrum (n + 1)).obj Z) :=
  (iota n ((ihom F1C).obj Z)).symm ≪≫ asIso (phiB (evSpectrum 0) MapG MapG_eq_mapR F1C (Wa n) Z) ≪≫ (MapG.mapIso (lamWA1 n).symm.op).app Z ≪≫
    (phiG (0 + n + 1) PointedSSet.circle).app Z ≪≫
    Ωs.mapIso (evCast (by omega : 0 + n + 1 = n + 1) Z)

set_option maxHeartbeats 4000000 in
/-- The restriction along `(λ₀' ▷ F_nS⁰) ≫ λ` factored through `λ_{0+n}`. -/
lemma u_factor (n : ℕ) :
    (lam0' ▷ Wa n) ≫ (λ_ (Wa n)).hom = (lamWA1 n).hom ≫ lam (0 + n) ≫ (wIso n).hom := by
  have hw := lam_whisker 0 n (by omega)
  simp only [wIso, lamWA1, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [lam0', comp_whiskerRight, Category.assoc, ← reassoc_of% hw, Iso.hom_inv_id_assoc]

/-- The algebra of the level identity, with all objects abstract. -/
lemma chain_abs {C : Type*} [Category C] {Zn RZn MZ MRZ MU Mw Ml Ss W0 W1 Om : C}
    {r : Zn ⟶ RZn} {iZ : MZ ⟶ Zn} {iZi : Zn ⟶ MZ} {iR : MRZ ⟶ RZn} {iRi : RZn ⟶ MRZ}
    {a : MZ ⟶ MRZ} {p : MRZ ⟶ MU} {mu : MZ ⟶ MU} {mw : MZ ⟶ Mw} {ml : Mw ⟶ Ml} {mh : Ml ⟶ MU}
    {mi : MU ⟶ Ml} {g : Ml ⟶ W1} {c : W1 ⟶ Om} {gs : Mw ⟶ Ss} {uh : Ss ⟶ W0}
    {adj0 : W0 ⟶ W1} {ec : W0 ⟶ Zn} {eci : Zn ⟶ W0} {adj : Zn ⟶ Om}
    (hnat : a ≫ iR = iZ ≫ r) (hZ : iZi ≫ iZ = 𝟙 _) (hR : iR ≫ iRi = 𝟙 _)
    (hpre : a ≫ p = mu) (hu : mu = mw ≫ ml ≫ mh) (hcancel : mh ≫ mi = 𝟙 _)
    (hlm : ml ≫ g = gs ≫ uh ≫ adj0) (hio : iZ = mw ≫ gs ≫ uh ≫ ec) (hec : ec ≫ eci = 𝟙 _)
    (hcast : eci ≫ adj0 ≫ c = adj) :
    r ≫ iRi ≫ p ≫ mi ≫ g ≫ c = adj := by
  have hr : r = iZi ≫ a ≫ iR := by rw [hnat, ← Category.assoc, hZ, Category.id_comp]
  have he : iZi ≫ mw ≫ gs ≫ uh = eci := by
    calc iZi ≫ mw ≫ gs ≫ uh = (iZi ≫ mw ≫ gs ≫ uh) ≫ ec ≫ eci := by
          rw [hec, Category.comp_id]
      _ = (iZi ≫ iZ) ≫ eci := by rw [hio]; simp only [Category.assoc]
      _ = eci := by rw [hZ, Category.id_comp]
  calc r ≫ iRi ≫ p ≫ mi ≫ g ≫ c = iZi ≫ a ≫ (iR ≫ iRi) ≫ p ≫ mi ≫ g ≫ c := by
        rw [hr]; simp only [Category.assoc]
    _ = iZi ≫ mw ≫ ml ≫ (mh ≫ mi) ≫ g ≫ c := by
        rw [hR, Category.id_comp, ← Category.assoc a, hpre, hu]; simp only [Category.assoc]
    _ = (iZi ≫ mw ≫ gs ≫ uh) ≫ adj0 ≫ c := by
        rw [hcancel, Category.id_comp, ← Category.assoc ml, hlm]; simp only [Category.assoc]
    _ = adj := by rw [he, hcast]


/-- Restriction along a triple composite (generic). -/
lemma bif_comp3 {C D E : Type*} [Category C] [Category D] [Category E] (G : Cᵒᵖ ⥤ D ⥤ E)
    {A B B' B'' : C} {f : A ⟶ B''} {g : A ⟶ B} {h : B ⟶ B'} {k : B' ⟶ B''} (e : f = g ≫ h ≫ k)
    (Z : D) : (G.map f.op).app Z = (G.map k.op).app Z ≫ (G.map h.op).app Z ≫ (G.map g.op).app Z := by
  subst e
  simp only [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- Restriction along an isomorphism and its inverse cancels (generic). -/
lemma bif_iso_cancel {C D E : Type*} [Category C] [Category D] [Category E] (G : Cᵒᵖ ⥤ D ⥤ E)
    {A B : C} (e : A ≅ B) (Z : D) : (G.map e.hom.op).app Z ≫ (G.map e.inv.op).app Z = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, ← op_comp, e.inv_hom_id, op_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- The underlying map of a fourfold composite isomorphism (generic). -/
lemma hom_trans4 {C : Type*} [Category C] {A B D E F : C} (e1 : A ≅ B) (e2 : B ≅ D) (e3 : D ≅ E)
    (e4 : E ≅ F) {x1 : A ⟶ B} {x2 : B ⟶ D} {x3 : D ⟶ E} {x4 : E ⟶ F} (h1 : e1.hom = x1)
    (h2 : e2.hom = x2) (h3 : e3.hom = x3) (h4 : e4.hom = x4) :
    (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4).hom = x1 ≫ x2 ≫ x3 ≫ x4 := by
  subst h1 h2 h3 h4; rfl

/-- The underlying map of a fivefold composite isomorphism (generic). -/
lemma hom_trans5 {C : Type*} [Category C] {A B D E F G : C} (e1 : A ≅ B) (e2 : B ≅ D) (e3 : D ≅ E)
    (e4 : E ≅ F) (e5 : F ≅ G) {x1 : A ⟶ B} {x2 : B ⟶ D} {x3 : D ⟶ E} {x4 : E ⟶ F} {x5 : F ⟶ G}
    (h1 : e1.hom = x1) (h2 : e2.hom = x2) (h3 : e3.hom = x3) (h4 : e4.hom = x4)
    (h5 : e5.hom = x5) : (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5).hom = x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 := by
  subst h1 h2 h3 h4 h5; rfl

lemma bif_mapIso_hom {C D E : Type*} [Category C] [Category D] [Category E] (G : Cᵒᵖ ⥤ D ⥤ E)
    {A B : C} (e : A ≅ B) (Z : D) : ((G.mapIso e.op).app Z).hom = (G.map e.hom.op).app Z := rfl

lemma bif_mapIso_symm_hom {C D E : Type*} [Category C] [Category D] [Category E] (G : Cᵒᵖ ⥤ D ⥤ E)
    {A B : C} (e : A ≅ B) (Z : D) : ((G.mapIso e.symm.op).app Z).hom = (G.map e.inv.op).app Z := rfl

lemma comp_eq_of {C : Type*} [Category C] {X Y W : C} {f : X ⟶ Y} {L L' : Y ⟶ W} {adj : X ⟶ W}
    (hL : L = L') (h : f ≫ L' = adj) : f ≫ L = adj := hL ▸ h

lemma iso_app_hom {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (e : F ≅ G) (Z : C) :
    (e.app Z).hom = e.hom.app Z := rfl

lemma mapIso_hom' {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y : C} (e : X ≅ Y) :
    (F.mapIso e).hom = F.map e.hom := rfl

lemma asIso_hom' {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) [IsIso f] : (asIso f).hom = f := rfl

lemma symm_hom' {C : Type*} [Category C] {X Y : C} (e : X ≅ Y) : e.symm.hom = e.inv := rfl


/-- `pre` along a triple composite, transported to a bifunctor equal to `mapR R` (generic). -/
lemma phiB_pre_factor {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalClosed C] (R : C ⥤ D) (G : Cᵒᵖ ⥤ C ⥤ D) (hG : G = StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR R)
    {A X Z Y1 Y2 : C} (φ : Z ⟶ (ihom A).obj Z) {u : A ⊗ X ⟶ X} (g : A ⊗ X ⟶ Y1) (h : Y1 ⟶ Y2)
    (k : Y2 ⟶ X) (H : (ihom X).map φ ≫ phi A X Z = (pre u).app Z) (hu : u = g ≫ h ≫ k) :
    (G.obj (op X)).map φ ≫ phiB R G hG A X Z =
      (G.map k.op).app Z ≫ (G.map h.op).app Z ≫ (G.map g.op).app Z := by
  rw [phiB_pre R G hG φ u H, bif_comp3 G hu Z]

/-- The algebra of the level identity, with all objects abstract. -/
lemma chain_abs2 {C : Type*} [Category C] {Zn RZn MZ MRZ MU Mw Ml Ss W0 W1 Om : C}
    {r : Zn ⟶ RZn} {iZ : MZ ⟶ Zn} {iZi : Zn ⟶ MZ} {iR : MRZ ⟶ RZn} {iRi : RZn ⟶ MRZ}
    {a : MZ ⟶ MRZ} {p : MRZ ⟶ MU} {mw : MZ ⟶ Mw} {ml : Mw ⟶ Ml} {mh : Ml ⟶ MU}
    {mi : MU ⟶ Ml} {g : Ml ⟶ W1} {c : W1 ⟶ Om} {gs : Mw ⟶ Ss} {uh : Ss ⟶ W0}
    {adj0 : W0 ⟶ W1} {ec : W0 ⟶ Zn} {eci : Zn ⟶ W0} {adj : Zn ⟶ Om}
    (hnat : a ≫ iR = iZ ≫ r) (hZ : iZi ≫ iZ = 𝟙 _) (hR : iR ≫ iRi = 𝟙 _)
    (hpre : a ≫ p = mw ≫ ml ≫ mh) (hcancel : mh ≫ mi = 𝟙 _)
    (hlm : ml ≫ g = gs ≫ uh ≫ adj0) (hio : iZ = mw ≫ gs ≫ uh ≫ ec) (hec : ec ≫ eci = 𝟙 _)
    (hcast : eci ≫ adj0 ≫ c = adj) :
    r ≫ iRi ≫ p ≫ mi ≫ g ≫ c = adj :=
  chain_abs hnat hZ hR hpre rfl hcancel hlm hio hec hcast


/-- **Level `n` of `r_Z` is the adjoint structure map.** -/
theorem rMap_level (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map (rMap Z) ≫ (Lc n Z).hom = adjStruct Z n := by
  have hL := hom_trans5 _ _ _ _ _ (symm_hom' (iota n ((ihom F1C).obj Z)))
    (asIso_hom' (phiB (evSpectrum 0) MapG MapG_eq_mapR F1C (Wa n) Z)) (bif_mapIso_symm_hom MapG (lamWA1 n) Z)
    (iso_app_hom (phiG (0 + n + 1) PointedSSet.circle) Z)
    (mapIso_hom' Ωs (evCast (by omega : 0 + n + 1 = n + 1) Z))
  have h4 := phiB_pre_factor (evSpectrum 0) MapG MapG_eq_mapR (rMap Z) (lamWA1 n).hom (lam (0 + n))
    (wIso n).hom (pre_comp_eq (Wa n) Z) (u_factor n)
  have h8 := hom_trans4 _ _ (unitHomIso ((evSpectrum (0 + n)).obj Z)) (evCast (Nat.zero_add n) Z)
    (bif_mapIso_hom MapG (wIso n) Z) (iso_app_hom (phiG (0 + n) (𝟙_ PointedSSet.{0})) Z) rfl rfl
  have h8' : (iota n Z).hom = _ := h8
  exact comp_eq_of hL (chain_abs2 (iota_natural n (rMap Z)) (iota n Z).inv_hom_id
    (iota n ((ihom F1C).obj Z)).hom_inv_id h4 (bif_iso_cancel MapG (lamWA1 n) Z) (lam_map Z (0 + n))
    h8' (evCast (Nat.zero_add n) Z).hom_inv_id (adjStruct_cast (Nat.zero_add n) Z))

end

end StableAdams.ConnectiveComplexKTheory.SymStab
