module

public import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.OneStepExtension
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Maps into a one-step extension

Let `D : OneStep.Data U` extend the `n`-truncated simplicial object `U` by a new term `Y`, and let
`W` be an `(n+1)`-truncated simplicial object. A map `W ⟶ D.extend` is determined by a map
`φ : W|_{≤ n} ⟶ U` and a map `ψ : W_{n+1} ⟶ Y`, subject to compatibility with faces
(`ψ ≫ m ≫ π β = W(β) ≫ φ_b`) and with degeneracies indexed by epimorphisms
(`W(e) ≫ ψ = φ_b ≫ lift e`) (`OneStep.Data.homInto`).
-/

universe v u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace OneStep

namespace Data

variable {C : Type u} [Category.{v} C] {n : ℕ} {U : SimplicialObject.Truncated C n} (D : Data U)
  {W : SimplicialObject.Truncated C (n + 1)}
  (φ : (SimplicialObject.Truncated.trunc C (n + 1) n (by omega)).obj W ⟶ U)
  (ψ : W.obj (op ⟨⦋n + 1⦌, le_rfl⟩) ⟶ D.Y)

/-- The components of `φ` with source a term of `W`. -/
abbrev φb {b : SimplexCategory} (hb : b.len ≤ n) : W.obj (op ⟨b, by omega⟩) ⟶ Uo U hb :=
  φ.app (op ⟨b, hb⟩)

omit D in
lemma φb_nat {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b') :
    Wm (W := W) (by omega) (by omega) t ≫ φb φ hb = φb φ hb' ≫ Um U hb hb' t :=
  φ.naturality (Quiver.Hom.op (ObjectProperty.homMk
    (X := (⟨b, hb⟩ : SimplexCategory.Truncated n)) (Y := ⟨b', hb'⟩) t))

variable (hface : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌),
    ψ ≫ D.m ≫ D.π hb β = Wm (W := W) (by omega) le_rfl β ≫ φb φ hb)
  (hdegen : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e),
    Wm (W := W) le_rfl (by omega) e ≫ ψ = φb φ hb ≫ D.lift hb e he)

/-- The components of the map into the extension. -/
noncomputable def compI (a : ℕ) (ha : a ≤ n + 1) : W.obj (op ⟨⦋a⦌, ha⟩) ⟶ D.objE a :=
  if h : a ≤ n then φ.app (op ⟨⦋a⦌, h⟩) ≫ eqToHom (D.objE_low h).symm
  else eqToHom (by
    obtain rfl : a = n + 1 := (by omega)
    rfl) ≫ ψ ≫ eqToHom (D.objE_top h).symm

lemma compI_low {a : ℕ} (h : a ≤ n) :
    D.compI φ ψ a (by omega) = φb φ (b := ⦋a⦌) h ≫ eqToHom (D.objE_low h).symm := by
  rw [compI, dite_eq_left h]

lemma compI_top : D.compI φ ψ (n + 1) le_rfl = ψ ≫ eqToHom (D.objE_top (by omega)).symm := by
  rw [compI, dite_eq_right (by omega)]
  simp

include hdegen in
lemma comp_liftAny {b : SimplexCategory} (hb : b.len ≤ n) (g : ⦋n + 1⦌ ⟶ b) :
    Wm (W := W) le_rfl (by omega) g ≫ ψ = φb φ hb ≫ D.liftAny hb g := by
  rw [liftAny, ← Category.assoc, ← φb_nat, Category.assoc, ← hdegen, ← Category.assoc, ← Wm_comp,
    CategoryTheory.Limits.image.fac]

include hface hdegen in
lemma comp_endoMap (g : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) :
    Wm (W := W) le_rfl le_rfl g ≫ ψ = ψ ≫ D.endoMap g := by
  rcases endo_cases g with rfl | ⟨k, hk, e, he, β, rfl⟩
  · rw [endoMap_id, Category.comp_id]
    exact (congrArg (· ≫ ψ) (W.map_id _)).trans (Category.id_comp _)
  · rw [D.endoMap_fac hk e, Wm_comp le_rfl (by omega), Category.assoc, hdegen, ← Category.assoc,
      ← hface, Category.assoc, Category.assoc]

include hface hdegen in
lemma compI_mapE {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n + 1) (g : ⦋a⦌ ⟶ ⦋b⦌) :
    Wm (W := W) ha hb g ≫ D.compI φ ψ a ha = D.compI φ ψ b hb ≫ D.mapE ha hb g := by
  rcases Nat.lt_or_ge n a with ha' | ha' <;> rcases Nat.lt_or_ge n b with hb' | hb'
  · obtain rfl : a = n + 1 := by omega
    obtain rfl : b = n + 1 := by omega
    rw [mapE_TT, compI_top, ← Category.assoc, comp_endoMap D φ ψ hface hdegen, Category.assoc,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · obtain rfl : a = n + 1 := by omega
    rw [mapE_TL _ hb', compI_top, compI_low _ _ _ hb', ← Category.assoc,
      comp_liftAny _ _ _ hdegen, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  · obtain rfl : b = n + 1 := by omega
    rw [mapE_LT _ ha', compI_top, compI_low _ _ _ ha', Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, ← Category.assoc, ← hface]
    simp only [Category.assoc]
  · rw [mapE_LL _ ha' hb', compI_low _ _ _ ha', compI_low _ _ _ hb', Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc, φb_nat,
      Category.assoc]

/-- **The map into the extension** determined by `φ` and `ψ`. -/
noncomputable def homInto : W ⟶ D.extend where
  app x := D.compI φ ψ x.unop.obj.len x.unop.property
  naturality {x y} f := D.compI_mapE φ ψ hface hdegen y.unop.property x.unop.property f.unop.hom

lemma homInto_app_low {a : ℕ} (h : a ≤ n) :
    (D.homInto φ ψ hface hdegen).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) =
      φ.app (op ⟨⦋a⦌, h⟩) ≫ eqToHom (D.objE_low h).symm :=
  D.compI_low φ ψ h

lemma homInto_app_top :
    (D.homInto φ ψ hface hdegen).app (op ⟨⦋n + 1⦌, le_rfl⟩) =
      ψ ≫ eqToHom D.extend_obj_top.symm :=
  D.compI_top φ ψ

/-- The map into the extension restricts to `φ`. -/
lemma trunc_map_homInto :
    (SimplicialObject.Truncated.trunc C (n + 1) n (by omega)).map
      (D.homInto φ ψ hface hdegen) = φ ≫ eqToHom D.trunc_extend.symm := by
  ext x
  obtain ⟨⟨⟨a⟩, ha⟩⟩ := x
  rw [NatTrans.comp_app, eqToHom_app]
  exact D.homInto_app_low φ ψ hface hdegen ha

end Data

end OneStep

end StableAdams.EtaleHomotopyType
