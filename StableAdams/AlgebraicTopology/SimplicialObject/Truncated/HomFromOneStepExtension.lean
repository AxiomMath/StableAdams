module

public import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.OneStepExtension
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Maps out of a one-step extension, after a functor

For `D : OneStep.Data U` in `C`, a functor `F : C ⥤ C'` and an `(n+1)`-truncated `W` in `C'`, a map
`D.extend ⋙ F ⟶ W` is determined by `φ : U ⋙ F ⟶ W|_{≤ n}` and `ψ : F.obj D.Y ⟶ W_{n+1}` compatible
with faces and degeneracies (`OneStep.Data.extendHomF`). For `F = 𝟭` this is `extendHom`.
-/

universe v u v' u'

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace OneStep

namespace Data

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] (F : C ⥤ C') {n : ℕ}
  {U : SimplicialObject.Truncated C n} (D : Data U) {W : SimplicialObject.Truncated C' (n + 1)}
  (φ : U ⋙ F ⟶ (SimplicialObject.Truncated.trunc C' (n + 1) n (by omega)).obj W)
  (ψ : F.obj D.Y ⟶ W.obj (op ⟨⦋n + 1⦌, le_rfl⟩))

/-- The components of `φ`, with target a term of `W`. -/
abbrev φF {b : SimplexCategory} (hb : b.len ≤ n) : F.obj (Uo U hb) ⟶ W.obj (op ⟨b, by omega⟩) :=
  φ.app (op ⟨b, hb⟩)

omit D in
lemma φF_nat {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b') :
    F.map (Um U hb hb' t) ≫ φF F φ hb = φF F φ hb' ≫ Wm (W := W) (by omega) (by omega) t :=
  φ.naturality (Quiver.Hom.op (ObjectProperty.homMk
    (X := (⟨b, hb⟩ : SimplexCategory.Truncated n)) (Y := ⟨b', hb'⟩) t))

/-- The components of the extended map. -/
noncomputable def compEF (a : ℕ) (ha : a ≤ n + 1) : F.obj (D.objE a) ⟶ W.obj (op ⟨⦋a⦌, ha⟩) :=
  if h : a ≤ n then F.map (eqToHom (D.objE_low h)) ≫ φ.app (op ⟨⦋a⦌, h⟩)
  else F.map (eqToHom (D.objE_top h)) ≫ ψ ≫ eqToHom (by
    obtain rfl : a = n + 1 := (by omega)
    rfl)

lemma compEF_low {a : ℕ} (h : a ≤ n) :
    D.compEF F φ ψ a (by omega) = F.map (eqToHom (D.objE_low h)) ≫ φF F φ (b := ⦋a⦌) h := by
  rw [compEF, dite_eq_left h]

lemma compEF_top : D.compEF F φ ψ (n + 1) le_rfl = F.map (eqToHom (D.objE_top (by omega))) ≫ ψ := by
  rw [compEF, dite_eq_right (by omega)]
  simp

variable (hface : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌),
    ψ ≫ Wm (W := W) (by omega) le_rfl β = F.map (D.m ≫ D.π hb β) ≫ φF F φ hb)
  (hdegen : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e),
    F.map (D.lift hb e he) ≫ ψ = φF F φ hb ≫ Wm (W := W) le_rfl (by omega) e)

include hdegen in
lemma liftAny_comp_ψF {b : SimplexCategory} (hb : b.len ≤ n) (g : ⦋n + 1⦌ ⟶ b) :
    F.map (D.liftAny hb g) ≫ ψ = φF F φ hb ≫ Wm (W := W) le_rfl (by omega) g := by
  rw [liftAny, F.map_comp, Category.assoc, hdegen, ← Category.assoc, φF_nat, Category.assoc,
    ← Wm_comp, CategoryTheory.Limits.image.fac]

include hface hdegen in
lemma endoMap_comp_ψF (g : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) :
    F.map (D.endoMap g) ≫ ψ = ψ ≫ Wm (W := W) le_rfl le_rfl g := by
  rcases endo_cases g with rfl | ⟨k, hk, e, he, β, rfl⟩
  · rw [endoMap_id, F.map_id, Category.id_comp]
    exact (Category.comp_id _).symm.trans (congrArg _ (W.map_id _).symm)
  · rw [D.endoMap_fac hk e, F.map_comp, F.map_comp, Category.assoc, Category.assoc, hdegen,
      Wm_comp le_rfl (by omega), ← Category.assoc, ← Category.assoc, ← F.map_comp, ← hface,
      Category.assoc]

include hface hdegen in
lemma mapE_compEF {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n + 1) (g : ⦋a⦌ ⟶ ⦋b⦌) :
    F.map (D.mapE ha hb g) ≫ D.compEF F φ ψ a ha = D.compEF F φ ψ b hb ≫ Wm ha hb g := by
  rcases Nat.lt_or_ge n a with ha' | ha' <;> rcases Nat.lt_or_ge n b with hb' | hb'
  · obtain rfl : a = n + 1 := by omega
    obtain rfl : b = n + 1 := by omega
    rw [mapE_TT, compEF_top]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [endoMap_comp_ψF F D φ ψ hface hdegen]
  · obtain rfl : a = n + 1 := by omega
    rw [mapE_TL _ hb', compEF_top, compEF_low _ _ _ _ hb']
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [liftAny_comp_ψF F D φ ψ hdegen]
  · obtain rfl : b = n + 1 := by omega
    rw [mapE_LT _ ha', compEF_top, compEF_low _ _ _ _ ha']
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [hface, Functor.map_comp, Category.assoc]
  · rw [mapE_LL _ ha' hb', compEF_low _ _ _ _ ha', compEF_low _ _ _ _ hb']
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [φF_nat]

/-- **The extension of a map along a functor.** -/
noncomputable def extendHomF : D.extend ⋙ F ⟶ W where
  app x := D.compEF F φ ψ x.unop.obj.len x.unop.property
  naturality {x y} f := D.mapE_compEF F φ ψ hface hdegen y.unop.property x.unop.property f.unop.hom

lemma extendHomF_app_low {a : ℕ} (h : a ≤ n) :
    (D.extendHomF F φ ψ hface hdegen).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) =
      F.map (eqToHom (D.objE_low h)) ≫ φ.app (op ⟨⦋a⦌, h⟩) :=
  D.compEF_low F φ ψ h

lemma extendHomF_app_top :
    (D.extendHomF F φ ψ hface hdegen).app (op ⟨⦋n + 1⦌, le_rfl⟩) =
      F.map (eqToHom D.extend_obj_top) ≫ ψ :=
  D.compEF_top F φ ψ

lemma trunc_map_extendHomF :
    (SimplicialObject.Truncated.trunc C' (n + 1) n (by omega)).map
      (D.extendHomF F φ ψ hface hdegen) = Functor.whiskerRight (eqToHom D.trunc_extend) F ≫ φ := by
  ext x
  obtain ⟨⟨⟨a⟩, ha⟩⟩ := x
  rw [NatTrans.comp_app, Functor.whiskerRight_app, eqToHom_app]
  exact D.extendHomF_app_low F φ ψ hface hdegen ha

end Data

end OneStep

end StableAdams.EtaleHomotopyType
