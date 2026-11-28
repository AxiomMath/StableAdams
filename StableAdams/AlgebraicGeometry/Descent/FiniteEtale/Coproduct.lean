module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.BaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Faithful
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Effectivity over a disjoint union of bases (Lemma C)

* `pullFE_map_eq_of_cover`: two maps of finite étale objects over `Y` that agree after `pullFE` along two maps whose
  ranges cover `Y` are equal;
* `exists_coprod_hom`, `exists_coprod_iso`: maps (isomorphisms) of finite étale objects over `X₁ ⨿ X₂` are glued from
  maps (isomorphisms) over `X₁` and `X₂`;
* `pull_eq_of_comm`, `comm_of_pull₂`: descent compatibility is reflected along two squares whose `uR` maps jointly
  cover the kernel pair;
* **`essSurj_coprodMap`**: effectivity along `p₁` and `p₂` implies effectivity along `coprod.map p₁ p₂`.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

/-! ### Joint faithfulness -/

/-- **Joint faithfulness**: maps of finite étale objects over `Y` agreeing after `pullFE` along two maps whose
ranges cover `Y` are equal. -/
theorem pullFE_map_eq_of_cover {Y₁ Y₂ Y : Scheme.{u}} (j₁ : Y₁ ⟶ Y) (j₂ : Y₂ ⟶ Y)
    (hcov : ∀ y : Y, y ∈ Set.range j₁ ∨ y ∈ Set.range j₂) {A B : FiniteEtaleOver Y} (φ φ' : A ⟶ B)
    (h₁ : (pullFE j₁).map φ = (pullFE j₁).map φ') (h₂ : (pullFE j₂).map φ = (pullFE j₂).map φ') : φ = φ' := by
  have hq : ∀ {Y₀ : Scheme.{u}} (j : Y₀ ⟶ Y), (pullFE j).map φ = (pullFE j).map φ' →
      pullback.fst A.obj.hom j ≫ φ.hom.left = pullback.fst A.obj.hom j ≫ φ'.hom.left := by
    intro Y₀ j h
    have hl : ((pullFE j).map φ).hom.left = ((pullFE j).map φ').hom.left := by rw [h]
    have := congrArg (· ≫ pullback.fst B.obj.hom j) hl
    simpa [pullFE] using this
  have hs : Surjective (coprod.desc (pullback.fst A.obj.hom j₁) (pullback.fst A.obj.hom j₂)) := by
    refine ⟨fun a => ?_⟩
    rcases hcov (A.obj.hom a) with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback a y hy.symm
      refine ⟨(coprod.inl : pullback A.obj.hom j₁ ⟶ pullback A.obj.hom j₁ ⨿ pullback A.obj.hom j₂) w, ?_⟩
      rw [← Scheme.Hom.comp_apply, coprod.inl_desc, hw]
    · obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback a y hy.symm
      refine ⟨(coprod.inr : pullback A.obj.hom j₂ ⟶ pullback A.obj.hom j₁ ⨿ pullback A.obj.hom j₂) w, ?_⟩
      rw [← Scheme.Hom.comp_apply, coprod.inr_desc, hw]
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact eq_of_comp_eq_of_surjective B.obj.hom A.obj.hom φ.hom.left φ'.hom.left (Over.w φ.hom)
    (Over.w φ'.hom) (coprod.desc (pullback.fst A.obj.hom j₁) (pullback.fst A.obj.hom j₂)) (coprod.hom_ext (by simpa using hq j₁ h₁) (by simpa using hq j₂ h₂))

/-! ### Gluing over a disjoint union -/

section coprod

variable {X₁ X₂ : Scheme.{u}}

lemma mem_range_inl_or_inr (x : (X₁ ⨿ X₂ : Scheme.{u})) :
    x ∈ Set.range (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) ∨ x ∈ Set.range (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) := by
  have h := (isCompl_range_inl_inr X₁ X₂).sup_eq_top
  have : x ∈ (Set.range (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) ⊔ Set.range (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)) := by
    rw [h]; trivial
  exact this

lemma isCompl_pullback_inl_inr (A : Over (X₁ ⨿ X₂)) :
    IsCompl (pullback.fst A.hom (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)).opensRange
      (pullback.fst A.hom (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)).opensRange := by
  rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackFst]
  convert! (isCompl_range_inl_inr X₁ X₂).map (CompleteLatticeHom.setPreimage A.hom)
  simp [isCompl_iff, disjoint_iff, codisjoint_iff, ← TopologicalSpace.Opens.coe_inj]

/-- `A` is the disjoint union of its restrictions to `X₁` and `X₂`. -/
noncomputable def coprodIsColimit (A : Over (X₁ ⨿ X₂)) :
    IsColimit (BinaryCofan.mk (pullback.fst A.hom (coprod.inl : X₁ ⟶ X₁ ⨿ X₂))
      (pullback.fst A.hom (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))) :=
  (nonempty_isColimit_binaryCofanMk_of_isCompl _ _ (isCompl_pullback_inl_inr A)).some

/-- **Joint fullness over a disjoint union.** -/
theorem exists_coprod_hom {A B : FiniteEtaleOver (X₁ ⨿ X₂)}
    (a₁ : (pullFE (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)).obj A ⟶ (pullFE (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)).obj B)
    (a₂ : (pullFE (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)).obj A ⟶ (pullFE (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)).obj B) :
    ∃ a : A ⟶ B, (pullFE coprod.inl).map a = a₁ ∧ (pullFE coprod.inr).map a = a₂ := by
  let hc := coprodIsColimit A.obj
  let b₁ : pullback A.obj.hom (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) ⟶ pullback B.obj.hom (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) :=
    a₁.hom.left
  let b₂ : pullback A.obj.hom (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) ⟶ pullback B.obj.hom (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) :=
    a₂.hom.left
  have hw₁ : b₁ ≫ pullback.snd B.obj.hom coprod.inl = pullback.snd A.obj.hom coprod.inl := Over.w a₁.hom
  have hw₂ : b₂ ≫ pullback.snd B.obj.hom coprod.inr = pullback.snd A.obj.hom coprod.inr := Over.w a₂.hom
  obtain ⟨l, hl₁, hl₂⟩ := BinaryCofan.IsColimit.desc' hc
    (b₁ ≫ pullback.fst B.obj.hom coprod.inl) (b₂ ≫ pullback.fst B.obj.hom coprod.inr)
  simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr] at hl₁ hl₂
  have k₁ : pullback.fst A.obj.hom coprod.inl ≫ l ≫ B.obj.hom =
      pullback.fst A.obj.hom coprod.inl ≫ A.obj.hom := by
    rw [← Category.assoc, hl₁, Category.assoc, pullback.condition, ← Category.assoc, hw₁, pullback.condition]
  have k₂ : pullback.fst A.obj.hom coprod.inr ≫ l ≫ B.obj.hom =
      pullback.fst A.obj.hom coprod.inr ≫ A.obj.hom := by
    rw [← Category.assoc, hl₂, Category.assoc, pullback.condition, ← Category.assoc, hw₂, pullback.condition]
  have hw : l ≫ B.obj.hom = A.obj.hom := by
    refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
    · simpa only [BinaryCofan.mk_inl] using k₁
    · simpa only [BinaryCofan.mk_inr] using k₂
  refine ⟨ObjectProperty.homMk (Over.homMk l hw), ?_, ?_⟩
  · refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    show pullback.lift (pullback.fst _ _ ≫ l) (pullback.snd _ _) _ = a₁.hom.left
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; exact hl₁
    · rw [pullback.lift_snd]; exact hw₁.symm
  · refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    show pullback.lift (pullback.fst _ _ ≫ l) (pullback.snd _ _) _ = a₂.hom.left
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; exact hl₂
    · rw [pullback.lift_snd]; exact hw₂.symm

/-- **Isomorphisms glue over a disjoint union.** -/
theorem exists_coprod_iso {A B : FiniteEtaleOver (X₁ ⨿ X₂)}
    (e₁ : (pullFE (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)).obj A ≅ (pullFE (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)).obj B)
    (e₂ : (pullFE (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)).obj A ≅ (pullFE (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)).obj B) :
    ∃ e : A ≅ B, (pullFE coprod.inl).map e.hom = e₁.hom ∧ (pullFE coprod.inr).map e.hom = e₂.hom := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_coprod_hom e₁.hom e₂.hom
  obtain ⟨b, hb₁, hb₂⟩ := exists_coprod_hom e₁.inv e₂.inv
  refine ⟨⟨a, b, ?_, ?_⟩, ha₁, ha₂⟩
  · refine pullFE_map_eq_of_cover coprod.inl coprod.inr mem_range_inl_or_inr _ _ ?_ ?_
    · rw [Functor.map_comp, ha₁, hb₁, e₁.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [Functor.map_comp, ha₂, hb₂, e₂.hom_inv_id, CategoryTheory.Functor.map_id]
  · refine pullFE_map_eq_of_cover coprod.inl coprod.inr mem_range_inl_or_inr _ _ ?_ ?_
    · rw [Functor.map_comp, ha₁, hb₁, e₁.inv_hom_id, CategoryTheory.Functor.map_id]
    · rw [Functor.map_comp, ha₂, hb₂, e₂.inv_hom_id, CategoryTheory.Functor.map_id]

end coprod

/-! ### Descent compatibility along two squares -/

section square

variable {X Z X' Z' : Scheme.{u}} {p : X ⟶ Z} {p' : X' ⟶ Z'} (u : X' ⟶ X) (g : Z' ⟶ Z)
  (hsq : u ≫ p = p' ≫ g)

/-- The compatibility of a pulled-back morphism gives the equality of the two composites after `pb uR`
(the computation of `comm_of_pull'`). -/
lemma pull_eq_of_comm {D D' : Datum p} (f : D.V ⟶ D'.V)
    (hc : (pb (p₁ p')).map ((pb u).map f.hom) ≫ (pullθ u g hsq D'.V.obj D'.θ).hom =
      (pullθ u g hsq D.V.obj D.θ).hom ≫ (pb (p₂ p')).map ((pb u).map f.hom)) :
    (pb (uR u g hsq)).map ((pb (p₁ p)).map f.hom ≫ D'.θ.hom) =
      (pb (uR u g hsq)).map (D.θ.hom ≫ (pb (p₂ p)).map f.hom) := by
  apply pb_hom_ext
  simp only [pb_map_left, pullback.lift_fst]
  let y := pullback.fst ((pb (p₁ p)).obj D.V.obj).hom (uR u g hsq)
  let r' := pullback.snd ((pb (p₁ p)).obj D.V.obj).hom (uR u g hsq)
  have hyr : y ≫ pullback.snd D.V.obj.hom (p₁ p) = r' ≫ uR u g hsq := pullback.condition
  have hv' : (y ≫ pullback.fst D.V.obj.hom (p₁ p)) ≫ D.V.obj.hom = (r' ≫ p₁ p') ≫ u := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hyr, Category.assoc, Category.assoc, uR_p₁]
  let v' : _ ⟶ ((pb u).obj D.V.obj).left := pullback.lift (y ≫ pullback.fst _ _) (r' ≫ p₁ p') hv'
  have hv'h : v' ≫ ((pb u).obj D.V.obj).hom = r' ≫ p₁ p' := pullback.lift_snd _ _ _
  have H1 := congrArg (· ≫ pullback.fst D'.V.obj.hom u)
    ((comm_iff_act ((pb u).obj D.V.obj) _ _ ((pb u).map f.hom)).1 hc v' r' hv'h)
  simp only [act_pull_fst, Category.assoc, pb_map_left, pullback.lift_fst, act_pull_fst_assoc] at H1
  change y ≫ ((pb (p₁ p)).map f.hom ≫ D'.θ.hom).left = y ≫ (D.θ.hom ≫ (pb (p₂ p)).map f.hom).left
  have hsnd : ∀ N : (pb (p₁ p)).obj D.V.obj ⟶ (pb (p₂ p)).obj D'.V.obj,
      N.left ≫ pullback.snd D'.V.obj.hom (p₂ p) = pullback.snd D.V.obj.hom (p₁ p) := fun N => Over.w N
  refine pullback.hom_ext (f := D'.V.obj.hom) (g := p₂ p) ?_ ?_
  · simp only [Over.comp_left, Category.assoc]
    rw [left_fst_eq_act D'.V.obj D'.θ.hom, comp_act, comp_act]
    simp only [pb_map_left, pullback.lift_fst, pullback.lift_snd]
    rw [← Category.assoc (D.θ.hom.left), left_fst_eq_act D.V.obj D.θ.hom, comp_act_assoc]
    rw [act_congr _ _ (v' := v' ≫ pullback.fst D.V.obj.hom u ≫ f.hom.left) (by simp [v'])
      hyr, act_congr _ _ (v' := v' ≫ pullback.fst D.V.obj.hom u) (by simp [v']) hyr]
    simpa only [Category.assoc] using H1
  · rw [Category.assoc, hsnd, Category.assoc, hsnd]

end square

section two

variable {X Z X₁ Z₁ X₂ Z₂ : Scheme.{u}} {p : X ⟶ Z} {p' : X₁ ⟶ Z₁} {p'' : X₂ ⟶ Z₂}
  (u₁ : X₁ ⟶ X) (g₁ : Z₁ ⟶ Z) (hsq₁ : u₁ ≫ p = p' ≫ g₁)
  (u₂ : X₂ ⟶ X) (g₂ : Z₂ ⟶ Z) (hsq₂ : u₂ ≫ p = p'' ≫ g₂)

/-- **Descent compatibility is reflected along two squares** whose maps of kernel pairs jointly cover. -/
lemma comm_of_pull₂
    (hcov : ∀ r : R p, r ∈ Set.range (uR u₁ g₁ hsq₁) ∨ r ∈ Set.range (uR u₂ g₂ hsq₂))
    {D D' : Datum p} (f : D.V ⟶ D'.V)
    (hc₁ : (pb (p₁ p')).map ((pb u₁).map f.hom) ≫ (pullθ u₁ g₁ hsq₁ D'.V.obj D'.θ).hom =
      (pullθ u₁ g₁ hsq₁ D.V.obj D.θ).hom ≫ (pb (p₂ p')).map ((pb u₁).map f.hom))
    (hc₂ : (pb (p₁ p'')).map ((pb u₂).map f.hom) ≫ (pullθ u₂ g₂ hsq₂ D'.V.obj D'.θ).hom =
      (pullθ u₂ g₂ hsq₂ D.V.obj D.θ).hom ≫ (pb (p₂ p'')).map ((pb u₂).map f.hom)) :
    (pb (p₁ p)).map f.hom ≫ D'.θ.hom = D.θ.hom ≫ (pb (p₂ p)).map f.hom := by
  let M : (pullFE (p₁ p)).obj D.V ⟶ (pullFE (p₂ p)).obj D'.V :=
    ObjectProperty.homMk ((pb (p₁ p)).map f.hom ≫ D'.θ.hom)
  let M' : (pullFE (p₁ p)).obj D.V ⟶ (pullFE (p₂ p)).obj D'.V :=
    ObjectProperty.homMk (D.θ.hom ≫ (pb (p₂ p)).map f.hom)
  suffices hMM : M = M' from congrArg (fun χ => χ.hom) hMM
  refine pullFE_map_eq_of_cover (uR u₁ g₁ hsq₁) (uR u₂ g₂ hsq₂) hcov M M' ?_ ?_
  · exact ObjectProperty.hom_ext _ (pull_eq_of_comm u₁ g₁ hsq₁ f hc₁)
  · exact ObjectProperty.hom_ext _ (pull_eq_of_comm u₂ g₂ hsq₂ f hc₂)

end two

/-! ### Effectivity over a disjoint union -/

section main

variable {X₁ X₂ S₁ S₂ : Scheme.{u}}

/-- The kernel pair of `coprod.map f₁ f₂` is covered by those of `f₁` and `f₂`. -/
lemma coprod_cover_R (f₁ : X₁ ⟶ S₁) (f₂ : X₂ ⟶ S₂) (r : R (coprod.map f₁ f₂)) :
    r ∈ Set.range (uR coprod.inl coprod.inl (coprod.inl_map f₁ f₂)) ∨
      r ∈ Set.range (uR coprod.inr coprod.inr (coprod.inr_map f₁ f₂)) := by
  have hc : (coprod.map f₁ f₂) (p₁ (coprod.map f₁ f₂) r) = (coprod.map f₁ f₂) (p₂ (coprod.map f₁ f₂) r) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  rw [uR, uR, Scheme.Pullback.range_map, Scheme.Pullback.range_map]
  rcases mem_range_inl_or_inr (p₁ (coprod.map f₁ f₂) r) with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
    rcases mem_range_inl_or_inr (p₂ (coprod.map f₁ f₂) r) with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exfalso
    rw [← hx, ← hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, coprod.inl_map, coprod.inr_map,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hc
    exact inl_ne_inr _ _ _ _ hc
  · exfalso
    rw [← hx, ← hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, coprod.inl_map, coprod.inr_map,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hc
    exact inl_ne_inr _ _ _ _ hc.symm
  · exact Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

/-- The disjoint union of finite étale objects. -/
noncomputable def coprodFE (U₁ : FiniteEtaleOver S₁) (U₂ : FiniteEtaleOver S₂) : FiniteEtaleOver (S₁ ⨿ S₂) :=
  ⟨Over.mk (coprod.map U₁.obj.hom U₂.obj.hom),
    ⟨IsZariskiLocalAtTarget.coprodMap (P := @IsFinite) _ _ U₁.property.1 U₂.property.1,
      IsZariskiLocalAtTarget.coprodMap (P := @Etale) _ _ U₁.property.2 U₂.property.2⟩⟩

/-- The restriction of `U₁ ⨿ U₂` to `S₁`. -/
noncomputable def coprodFEInl (U₁ : FiniteEtaleOver S₁) (U₂ : FiniteEtaleOver S₂) :
    (pullFE (coprod.inl : S₁ ⟶ S₁ ⨿ S₂)).obj (coprodFE U₁ U₂) ≅ U₁ :=
  ObjectProperty.isoMk _ (Over.isoMk (isPullback_inl_inl_coprodMap U₁.obj.hom U₂.obj.hom).flip.isoPullback.symm
    (by simp; rfl))

/-- The restriction of `U₁ ⨿ U₂` to `S₂`. -/
noncomputable def coprodFEInr (U₁ : FiniteEtaleOver S₁) (U₂ : FiniteEtaleOver S₂) :
    (pullFE (coprod.inr : S₂ ⟶ S₁ ⨿ S₂)).obj (coprodFE U₁ U₂) ≅ U₂ :=
  ObjectProperty.isoMk _ (Over.isoMk (isPullback_inr_inr_coprodMap U₁.obj.hom U₂.obj.hom).flip.isoPullback.symm
    (by simp; rfl))

/-- The isomorphism of finite étale objects underlying an isomorphism of data. -/
@[simps]
noncomputable def Datum.isoV {X Z : Scheme.{u}} {p : X ⟶ Z} {D D' : Datum p} (e : D ≅ D') : D.V ≅ D'.V where
  hom := (e.hom : Datum.Hom D D').f
  inv := (e.inv : Datum.Hom D' D).f
  hom_inv_id := by rw [← Datum.comp_f, e.hom_inv_id, Datum.id_f]
  inv_hom_id := by rw [← Datum.comp_f, e.inv_hom_id, Datum.id_f]

/-- **Effectivity over a disjoint union of bases.** -/
theorem essSurj_coprodMap {X₁ X₂ S₁ S₂ : Scheme.{u}} (p₁ : X₁ ⟶ S₁) (p₂ : X₂ ⟶ S₂)
    [(finiteEtaleToDescent p₁).EssSurj] [(finiteEtaleToDescent p₂).EssSurj] :
    (finiteEtaleToDescent (coprod.map p₁ p₂)).EssSurj where
  mem_essImage D := by
    have hsq₁ : coprod.inl ≫ coprod.map p₁ p₂ = p₁ ≫ coprod.inl := coprod.inl_map p₁ p₂
    have hsq₂ : coprod.inr ≫ coprod.map p₁ p₂ = p₂ ≫ coprod.inr := coprod.inr_map p₁ p₂
    let D₁ := (pullDatum coprod.inl coprod.inl hsq₁).obj D
    let D₂ := (pullDatum coprod.inr coprod.inr hsq₂).obj D
    let U₁ := (finiteEtaleToDescent p₁).objPreimage D₁
    let U₂ := (finiteEtaleToDescent p₂).objPreimage D₂
    let e₁ : (finiteEtaleToDescent p₁).obj U₁ ≅ D₁ := (finiteEtaleToDescent p₁).objObjPreimageIso D₁
    let e₂ : (finiteEtaleToDescent p₂).obj U₂ ≅ D₂ := (finiteEtaleToDescent p₂).objObjPreimageIso D₂
    let U := coprodFE U₁ U₂
    let β₁ : (pullDatum coprod.inl coprod.inl hsq₁).obj (can (coprod.map p₁ p₂) U) ≅ D₁ :=
      canPull _ _ hsq₁ U ≪≫ (finiteEtaleToDescent p₁).mapIso (coprodFEInl U₁ U₂) ≪≫ e₁
    let β₂ : (pullDatum coprod.inr coprod.inr hsq₂).obj (can (coprod.map p₁ p₂) U) ≅ D₂ :=
      canPull _ _ hsq₂ U ≪≫ (finiteEtaleToDescent p₂).mapIso (coprodFEInr U₁ U₂) ≪≫ e₂
    obtain ⟨e, he₁, he₂⟩ := exists_coprod_iso (Datum.isoV β₁) (Datum.isoV β₂)
    rw [Datum.isoV_hom] at he₁ he₂
    have hc₁ := (β₁.hom : Datum.Hom _ _).comm
    have hc₂ := (β₂.hom : Datum.Hom _ _).comm
    rw [← he₁] at hc₁
    rw [← he₂] at hc₂
    refine ⟨U, ⟨Datum.isoMk e ?_⟩⟩
    exact comm_of_pull₂ coprod.inl coprod.inl hsq₁ coprod.inr coprod.inr hsq₂ (coprod_cover_R p₁ p₂) e.hom
      hc₁ hc₂

end main

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
