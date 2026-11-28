module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# One-step (Reedy) extension of truncated simplicial objects

Let `U` be an `n`-truncated simplicial object of a category `C`. An `(n+1)`-truncated simplicial
object restricting to `U` with a prescribed term `Y` in degree `n+1` is given by:

* a "matching" object `M` with projections `π β : M ⟶ U_b` for all `β : [b] ⟶ [n+1]`, `b ≤ n`,
  natural in `β`;
* a map `m : Y ⟶ M` (whose composites with `π` are the faces);
* degeneracy lifts `λ e : U_b ⟶ Y`, indexed by the **epimorphisms** `e : [n+1] ⟶ [b]`, `b ≤ n`,
  compatible with epimorphisms (`λ (e ≫ t) = U(t) ≫ λ e`) and with the faces
  (`λ e ≫ m ≫ π β = U(β ≫ e)`).

This file constructs the extension (`extend`), with `trunc (extend D) = U` on the nose. Maps
out of degree `n + 1` are `m ≫ π`; maps into degree `n + 1` are computed from an epi–mono
factorization `α = e ≫ i` as `U(i) ≫ λ e`. A non-identity endomorphism `e ≫ β` of `[n+1]`
acts by `m ≫ π β ≫ λ e`. Independence of the factorization uses only the lifting property of
epimorphisms against monomorphisms in `SimplexCategory`.

Indexing the degeneracy lifts by epimorphisms only (rather than by all maps) is essential for the
rigid application: lifts along face maps are not determined by marks.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace OneStep

/-- Lifting in `SimplexCategory`: an epi–mono factorization is initial among factorizations
`e ≫ i` with `e` epi. -/
lemma exists_lift {a k₁ k₂ b : SimplexCategory} (e₁ : a ⟶ k₁) (i₁ : k₁ ⟶ b) (e₂ : a ⟶ k₂)
    (i₂ : k₂ ⟶ b) [Epi e₁] [Mono i₂] (h : e₁ ≫ i₁ = e₂ ≫ i₂) :
    ∃ l : k₁ ⟶ k₂, e₁ ≫ l = e₂ ∧ l ≫ i₂ = i₁ := by
  have : IsSplitEpi e₁ := isSplitEpi_of_epi e₁
  have : StrongEpi e₁ := inferInstance
  let sq : CommSq e₂ e₁ i₂ i₁ := ⟨h.symm⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

variable {C : Type u} [Category.{v} C] {n : ℕ} (U : SimplicialObject.Truncated C n)

/-- The value of `U` at a low object. -/
abbrev Uo {b : SimplexCategory} (hb : b.len ≤ n) : C := U.obj (op ⟨b, hb⟩)

/-- The action of `U` on a map between low objects. -/
abbrev Um {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b') :
    Uo U hb' ⟶ Uo U hb :=
  U.map (Quiver.Hom.op (ObjectProperty.homMk (X := (⟨b, hb⟩ : SimplexCategory.Truncated n))
    (Y := ⟨b', hb'⟩) t))

lemma Um_comp {b b' b'' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (hb'' : b''.len ≤ n) (t : b ⟶ b') (t' : b' ⟶ b'') :
    Um U hb hb'' (t ≫ t') = Um U hb' hb'' t' ≫ Um U hb hb' t := by
  rw [Um, Um, Um, ← U.map_comp]
  rfl

lemma Um_id {b : SimplexCategory} (hb : b.len ≤ n) : Um U hb hb (𝟙 b) = 𝟙 _ := by
  rw [Um, ← U.map_id]
  rfl

/-- The data of a one-step extension. -/
structure Data where
  /-- The matching object. -/
  M : C
  /-- Its projections. -/
  π : ∀ {b : SimplexCategory} (hb : b.len ≤ n), (b ⟶ ⦋n + 1⦌) → (M ⟶ Uo U hb)
  π_nat : ∀ {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b')
    (β : b' ⟶ ⦋n + 1⦌), π hb (t ≫ β) = π hb' β ≫ Um U hb hb' t
  /-- The new term. -/
  Y : C
  /-- Its map to the matching object. -/
  m : Y ⟶ M
  /-- The degeneracy lifts, indexed by epimorphisms. -/
  lift : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b), Epi e → (Uo U hb ⟶ Y)
  lift_epi : ∀ {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (t : b ⟶ b') (ht : Epi t),
    lift hb' (e ≫ t) (@epi_comp _ _ _ _ _ e he t ht) = Um U hb hb' t ≫ lift hb e he
  lift_m : ∀ {a b : SimplexCategory} (ha : a.len ≤ n) (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (β : a ⟶ ⦋n + 1⦌),
    lift hb e he ≫ m ≫ π ha β = Um U ha hb (β ≫ e)

variable {U} (D : Data U)

namespace Data

lemma len_image_le {a b : SimplexCategory} (α : a ⟶ b) (hb : b.len ≤ n) :
    (image α).len ≤ n :=
  (SimplexCategory.len_le_of_mono (image.ι α)).trans hb

/-- The extended degeneracy action `U_b ⟶ Y` of an arbitrary `α : [n+1] ⟶ [b]`. -/
noncomputable def liftAny {b : SimplexCategory} (hb : b.len ≤ n) (α : ⦋n + 1⦌ ⟶ b) :
    Uo U hb ⟶ D.Y :=
  Um U (len_image_le α hb) hb (image.ι α) ≫
    D.lift (len_image_le α hb) (factorThruImage α) inferInstance

/-- `liftAny` can be computed from any epi-first factorization. -/
lemma liftAny_fac {k b : SimplexCategory} (hk : k.len ≤ n) (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ k) [he : Epi e] (t : k ⟶ b) :
    D.liftAny hb (e ≫ t) = Um U hk hb t ≫ D.lift hk e he := by
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift (factorThruImage (e ≫ t)) (image.ι (e ≫ t))
    (e ≫ factorThruImage t) (image.ι t) (by simp)
  have hl : Epi l := by
    have : Epi (factorThruImage (e ≫ t) ≫ l) := by rw [hl₁]; exact epi_comp _ _
    exact epi_of_epi (factorThruImage (e ≫ t)) l
  have h₁ := D.lift_epi (len_image_le (e ≫ t) hb) (len_image_le t hb)
    (factorThruImage (e ≫ t)) inferInstance l hl
  have h₂ := D.lift_epi hk (len_image_le t hb) e he (factorThruImage t) inferInstance
  simp only [hl₁] at h₁
  rw [liftAny, ← hl₂, Um_comp U (len_image_le (e ≫ t) hb) (len_image_le t hb) hb, Category.assoc,
    ← h₁, h₂, ← Category.assoc, ← Um_comp, image.fac]

@[reassoc]
lemma lift_m' {a b : SimplexCategory} (ha : a.len ≤ n) (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (β : a ⟶ ⦋n + 1⦌) :
    D.lift hb e he ≫ D.m ≫ D.π ha β = Um U ha hb (β ≫ e) :=
  D.lift_m ha hb e he β

/-- `liftAny` on an epimorphism is the prescribed lift. -/
lemma liftAny_epi {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [he : Epi e] :
    D.liftAny hb e = D.lift hb e he := by
  have := D.liftAny_fac hb hb e (𝟙 b)
  rwa [Category.comp_id, Um_id, Category.id_comp] at this

/-- `liftAny` is compatible with composition in the target. -/
lemma liftAny_comp {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (α : ⦋n + 1⦌ ⟶ b) (t : b ⟶ b') :
    D.liftAny hb' (α ≫ t) = Um U hb hb' t ≫ D.liftAny hb α := by
  conv_lhs => rw [← image.fac α, Category.assoc]
  rw [D.liftAny_fac (len_image_le α hb) hb' (factorThruImage α), Um_comp U _ hb hb',
    Category.assoc]
  rfl

/-- The faces of a degeneracy lift. -/
@[reassoc]
lemma liftAny_m {a b : SimplexCategory} (ha : a.len ≤ n) (hb : b.len ≤ n)
    (α : ⦋n + 1⦌ ⟶ b) (β : a ⟶ ⦋n + 1⦌) :
    D.liftAny hb α ≫ D.m ≫ D.π ha β = Um U ha hb (β ≫ α) := by
  rw [liftAny, Category.assoc, D.lift_m, ← Um_comp, Category.assoc, image.fac]

/-- An endomorphism of `⦋n + 1⦌` whose image is not low is the identity. -/
lemma eq_id_of_not_low (φ : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) (h : ¬ (image φ).len ≤ n) : φ = 𝟙 _ := by
  have h₁ : (image φ).len = n + 1 := by
    have := SimplexCategory.len_le_of_mono (image.ι φ)
    simp only at this
    omega
  have : IsIso (factorThruImage φ) := by
    rw [SimplexCategory.isIso_iff_of_epi]; simp [h₁]
  have : IsIso (image.ι φ) := by
    rw [SimplexCategory.isIso_iff_of_mono]; simp [h₁]
  have : IsIso φ := by rw [← image.fac φ]; infer_instance
  exact SimplexCategory.eq_id_of_isIso φ

lemma not_low_id : ¬ (image (𝟙 ⦋n + 1⦌)).len ≤ n := by
  have : Mono (factorThruImage (𝟙 ⦋n + 1⦌)) :=
    mono_of_mono_fac (image.fac (𝟙 ⦋n + 1⦌))
  have := SimplexCategory.len_le_of_mono (factorThruImage (𝟙 ⦋n + 1⦌))
  simp only at this
  omega

/-- The action of an endomorphism of `⦋n + 1⦌` on the new term. -/
noncomputable def endoMap (φ : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) : D.Y ⟶ D.Y :=
  if h : (image φ).len ≤ n then
    D.m ≫ D.π h (image.ι φ) ≫ D.lift h (factorThruImage φ) inferInstance
  else 𝟙 _

lemma endoMap_id : D.endoMap (𝟙 _) = 𝟙 _ := by
  rw [endoMap, dite_eq_right not_low_id]

/-- The endomorphism action computed from any epi-first factorization through a low object. -/
lemma endoMap_fac {k : SimplexCategory} (hk : k.len ≤ n) (e : ⦋n + 1⦌ ⟶ k) [he : Epi e]
    (β : k ⟶ ⦋n + 1⦌) : D.endoMap (e ≫ β) = D.m ≫ D.π hk β ≫ D.lift hk e he := by
  by_cases h : (image (e ≫ β)).len ≤ n
  · rw [endoMap, dite_eq_left h]
    obtain ⟨l, hl₁, hl₂⟩ := exists_lift (e ≫ factorThruImage β) (image.ι β)
      (factorThruImage (e ≫ β)) (image.ι (e ≫ β)) (by simp)
    have hl : Epi l := by
      have : Epi ((e ≫ factorThruImage β) ≫ l) := by rw [hl₁]; infer_instance
      exact epi_of_epi (e ≫ factorThruImage β) l
    have hβ : (image β).len ≤ n := (SimplexCategory.len_le_of_epi (factorThruImage β)).trans hk
    have h₁ := D.lift_epi hk h e he (factorThruImage β ≫ l) (epi_comp _ _)
    simp only [← Category.assoc, hl₁] at h₁
    have key : D.π hk β = D.π h (image.ι (e ≫ β)) ≫ Um U hk h (factorThruImage β ≫ l) := by
      rw [← D.π_nat hk h, Category.assoc, hl₂, image.fac]
    rw [h₁, key, Category.assoc]
  · have h' := eq_id_of_not_low _ h
    have : Mono e := mono_of_mono_fac h'
    have := SimplexCategory.len_le_of_mono e
    simp only at this
    omega

lemma endo_cases (φ : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) :
    φ = 𝟙 _ ∨ ∃ (k : SimplexCategory) (_ : k.len ≤ n) (e : ⦋n + 1⦌ ⟶ k) (_ : Epi e)
      (β : k ⟶ ⦋n + 1⦌), φ = e ≫ β := by
  by_cases h : (image φ).len ≤ n
  · exact Or.inr ⟨_, h, factorThruImage φ, inferInstance, image.ι φ, (image.fac φ).symm⟩
  · exact Or.inl (eq_id_of_not_low φ h)

/-- The terms of the extension. -/
noncomputable def objE (k : ℕ) : C := if h : k ≤ n then Uo U (b := ⦋k⦌) h else D.Y

lemma objE_low {k : ℕ} (h : k ≤ n) : D.objE k = Uo U (b := ⦋k⦌) h := dite_eq_left h

lemma objE_top {k : ℕ} (h : ¬ k ≤ n) : D.objE k = D.Y := dite_eq_right h

lemma eq_top {k : ℕ} (h₁ : k ≤ n + 1) (h : ¬ k ≤ n) : (⦋k⦌ : SimplexCategory) = ⦋n + 1⦌ := by
  congr 1; omega

/-- The structure maps of the extension. -/
noncomputable def mapE {a b : ℕ} (ha₁ : a ≤ n + 1) (hb₁ : b ≤ n + 1) (g : ⦋a⦌ ⟶ ⦋b⦌) :
    D.objE b ⟶ D.objE a :=
  if ha : a ≤ n then
    if hb : b ≤ n then
      eqToHom (D.objE_low hb) ≫ Um U (b := ⦋a⦌) (b' := ⦋b⦌) ha hb g ≫
        eqToHom (D.objE_low ha).symm
    else
      eqToHom (D.objE_top hb) ≫ D.m ≫ D.π (b := ⦋a⦌) ha (g ≫ eqToHom (eq_top hb₁ hb)) ≫
        eqToHom (D.objE_low ha).symm
  else
    if hb : b ≤ n then
      eqToHom (D.objE_low hb) ≫ D.liftAny (b := ⦋b⦌) hb (eqToHom (eq_top ha₁ ha).symm ≫ g) ≫
        eqToHom (D.objE_top ha).symm
    else
      eqToHom (D.objE_top hb) ≫
        D.endoMap (eqToHom (eq_top ha₁ ha).symm ≫ g ≫ eqToHom (eq_top hb₁ hb)) ≫
        eqToHom (D.objE_top ha).symm

lemma mapE_LL {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (g : ⦋a⦌ ⟶ ⦋b⦌) :
    D.mapE (by omega) (by omega) g = eqToHom (D.objE_low hb) ≫
      Um U (b := ⦋a⦌) (b' := ⦋b⦌) ha hb g ≫ eqToHom (D.objE_low ha).symm := by
  rw [mapE, dite_eq_left ha, dite_eq_left hb]

lemma mapE_LT {a : ℕ} (ha : a ≤ n) (g : ⦋a⦌ ⟶ ⦋n + 1⦌) :
    D.mapE (by omega) le_rfl g = eqToHom (D.objE_top (by omega)) ≫ D.m ≫
      D.π (b := ⦋a⦌) ha g ≫ eqToHom (D.objE_low ha).symm := by
  rw [mapE, dite_eq_left ha, dite_eq_right (by omega)]
  simp

lemma mapE_TL {b : ℕ} (hb : b ≤ n) (g : ⦋n + 1⦌ ⟶ ⦋b⦌) :
    D.mapE le_rfl (by omega) g = eqToHom (D.objE_low hb) ≫ D.liftAny (b := ⦋b⦌) hb g ≫
      eqToHom (D.objE_top (by omega)).symm := by
  rw [mapE, dite_eq_right (by omega), dite_eq_left hb]
  simp

lemma mapE_TT (g : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) :
    D.mapE le_rfl le_rfl g = eqToHom (D.objE_top (by omega)) ≫ D.endoMap g ≫
      eqToHom (D.objE_top (by omega)).symm := by
  rw [mapE, dite_eq_right (by omega), dite_eq_right (by omega)]
  simp

lemma mapE_id {a : ℕ} (ha₁ : a ≤ n + 1) : D.mapE ha₁ ha₁ (𝟙 ⦋a⦌) = 𝟙 _ := by
  rcases Nat.lt_or_ge n a with h | h
  · obtain rfl : a = n + 1 := by omega
    rw [mapE_TT, endoMap_id]; simp
  · rw [mapE_LL _ h h, Um_id]; simp

lemma mapE_comp {a b c : ℕ} (ha₁ : a ≤ n + 1) (hb₁ : b ≤ n + 1) (hc₁ : c ≤ n + 1)
    (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) :
    D.mapE ha₁ hc₁ (f ≫ g) = D.mapE hb₁ hc₁ g ≫ D.mapE ha₁ hb₁ f := by
  rcases Nat.lt_or_ge n a with ha | ha <;> rcases Nat.lt_or_ge n b with hb | hb <;>
    rcases Nat.lt_or_ge n c with hc | hc
  · obtain rfl : a = n + 1 := by omega
    obtain rfl : b = n + 1 := by omega
    obtain rfl : c = n + 1 := by omega
    simp only [mapE_TT, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1; simp only [← Category.assoc]; congr 1
    rcases endo_cases f with rfl | ⟨k, hk, e, he, β, rfl⟩
    · simp [endoMap_id]
    rcases endo_cases g with rfl | ⟨k', hk', e', he', β', rfl⟩
    · simp [endoMap_id]
    rw [Category.assoc, D.endoMap_fac hk e, D.endoMap_fac hk' e', D.endoMap_fac hk e,
      show β ≫ e' ≫ β' = (β ≫ e') ≫ β' from (Category.assoc _ _ _).symm, D.π_nat hk hk']
    simp only [Category.assoc, D.lift_m'_assoc]
  · obtain rfl : a = n + 1 := by omega
    obtain rfl : b = n + 1 := by omega
    simp only [mapE_TT, mapE_TL _ hc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1; simp only [← Category.assoc]; congr 1
    rcases endo_cases f with rfl | ⟨k, hk, e, he, β, rfl⟩
    · simp [endoMap_id]
    rw [Category.assoc, D.liftAny_fac hk hc e, D.endoMap_fac hk e]
    simp only [D.liftAny_m_assoc hk hc]
  · obtain rfl : a = n + 1 := by omega
    obtain rfl : c = n + 1 := by omega
    simp only [mapE_TT, mapE_TL _ hb, mapE_LT _ hb, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    congr 1; simp only [← Category.assoc]; congr 1
    conv_lhs => rw [← image.fac f, Category.assoc]
    rw [D.endoMap_fac (len_image_le f hb) (factorThruImage f), D.π_nat _ hb, liftAny]
    simp only [Category.assoc]
  · obtain rfl : a = n + 1 := by omega
    simp only [mapE_TL _ hc, mapE_TL _ hb, mapE_LL _ hb hc, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [D.liftAny_comp hb hc]
    simp only [Category.assoc]
  · obtain rfl : b = n + 1 := by omega
    obtain rfl : c = n + 1 := by omega
    simp only [mapE_TT, mapE_LT _ ha, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1; simp only [← Category.assoc]; congr 1
    rcases endo_cases g with rfl | ⟨k, hk, e, he, β, rfl⟩
    · simp [endoMap_id]
    rw [D.endoMap_fac hk e]
    simp only [Category.assoc]
    rw [D.lift_m', ← D.π_nat ha hk, Category.assoc]
  · obtain rfl : b = n + 1 := by omega
    simp only [mapE_TL _ hc, mapE_LT _ ha, mapE_LL _ ha hc, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [D.liftAny_m_assoc ha hc]
  · obtain rfl : c = n + 1 := by omega
    simp only [mapE_LT _ ha, mapE_LT _ hb, mapE_LL _ ha hb, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [D.π_nat ha hb]
    simp only [Category.assoc]
  · simp only [mapE_LL _ ha hc, mapE_LL _ hb hc, mapE_LL _ ha hb, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [Um_comp U ha hb hc]
    simp only [Category.assoc]

/-- The one-step extension, an `(n + 1)`-truncated simplicial object. -/
noncomputable def extend : SimplicialObject.Truncated C (n + 1) where
  obj x := D.objE x.unop.obj.len
  map {x y} f := D.mapE y.unop.property x.unop.property f.unop.hom
  map_id x := D.mapE_id x.unop.property
  map_comp {x y z} f g := D.mapE_comp z.unop.property y.unop.property x.unop.property
    g.unop.hom f.unop.hom

/-- The extension restricts to `U` on the nose. -/
theorem trunc_extend : (SimplicialObject.Truncated.trunc C (n + 1) n).obj D.extend = U := by
  refine CategoryTheory.Functor.ext (fun x => D.objE_low x.unop.property) ?_
  intro x y f
  refine (D.mapE_LL y.unop.property x.unop.property f.unop.hom).trans ?_
  rfl

lemma extend_obj_top : D.extend.obj (op ⟨⦋n + 1⦌, le_rfl⟩) = D.Y :=
  D.objE_top (by simp)

/-- Faces out of the new degree are the components of `m`. -/
lemma extend_map_top_low {a : SimplexCategory} (ha : a.len ≤ n) (β : a ⟶ ⦋n + 1⦌) :
    D.extend.map (Quiver.Hom.op (ObjectProperty.homMk
        (X := (⟨a, by omega⟩ : SimplexCategory.Truncated (n + 1))) (Y := ⟨⦋n + 1⦌, le_rfl⟩) β)) =
      eqToHom D.extend_obj_top ≫ D.m ≫ D.π ha β ≫ eqToHom (D.objE_low ha).symm :=
  D.mapE_LT (a := a.len) ha β

/-- Degeneracies into the new degree are the prescribed lifts. -/
lemma extend_map_low_top {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [he : Epi e] :
    D.extend.map (Quiver.Hom.op (ObjectProperty.homMk
        (X := (⟨⦋n + 1⦌, le_rfl⟩ : SimplexCategory.Truncated (n + 1))) (Y := ⟨b, by omega⟩) e)) =
      eqToHom (D.objE_low hb) ≫ D.lift hb e he ≫ eqToHom D.extend_obj_top.symm := by
  refine (D.mapE_TL (b := b.len) hb e).trans ?_
  rw [D.liftAny_epi]
  rfl

/-! ### Maps out of a one-step extension -/

section hom

variable {W : SimplicialObject.Truncated C (n + 1)}
  (φ : U ⟶ (SimplicialObject.Truncated.trunc C (n + 1) n (by omega)).obj W)
  (ψ : D.Y ⟶ W.obj (op ⟨⦋n + 1⦌, le_rfl⟩))

/-- The action of `W` on maps between objects of length `≤ n + 1`. -/
abbrev Wm {b b' : SimplexCategory} (hb : b.len ≤ n + 1) (hb' : b'.len ≤ n + 1) (t : b ⟶ b') :
    W.obj (op ⟨b', hb'⟩) ⟶ W.obj (op ⟨b, hb⟩) :=
  W.map (Quiver.Hom.op (ObjectProperty.homMk
    (X := (⟨b, hb⟩ : SimplexCategory.Truncated (n + 1))) (Y := ⟨b', hb'⟩) t))

/-- The components of `φ`, with target a term of `W`. -/
abbrev φa {b : SimplexCategory} (hb : b.len ≤ n) : Uo U hb ⟶ W.obj (op ⟨b, by omega⟩) :=
  φ.app (op ⟨b, hb⟩)

omit D in
lemma φa_nat {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b') :
    Um U hb hb' t ≫ φa φ hb = φa φ hb' ≫ Wm (by omega) (by omega) t :=
  φ.naturality _

omit D in
lemma Wm_comp {b b' b'' : SimplexCategory} (hb : b.len ≤ n + 1) (hb' : b'.len ≤ n + 1)
    (hb'' : b''.len ≤ n + 1) (t : b ⟶ b') (t' : b' ⟶ b'') :
    Wm (W := W) hb hb'' (t ≫ t') = Wm hb' hb'' t' ≫ Wm hb hb' t := by
  rw [Wm, Wm, Wm, ← W.map_comp]
  rfl

/-- The components of the extended map. -/
noncomputable def compE (a : ℕ) (ha : a ≤ n + 1) : D.objE a ⟶ W.obj (op ⟨⦋a⦌, ha⟩) :=
  if h : a ≤ n then eqToHom (D.objE_low h) ≫ φ.app (op ⟨⦋a⦌, h⟩)
  else eqToHom (D.objE_top h) ≫ ψ ≫ eqToHom (by
    obtain rfl : a = n + 1 := (by omega)
    rfl)

lemma compE_low {a : ℕ} (h : a ≤ n) :
    D.compE φ ψ a (by omega) = eqToHom (D.objE_low h) ≫ φa φ (b := ⦋a⦌) h := by
  rw [compE, dite_eq_left h]

lemma compE_top : D.compE φ ψ (n + 1) le_rfl = eqToHom (D.objE_top (by omega)) ≫ ψ := by
  rw [compE, dite_eq_right (by omega)]
  simp

variable (hface : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌),
    ψ ≫ Wm (by omega) le_rfl β = D.m ≫ D.π hb β ≫ φa φ hb)
  (hdegen : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e),
    D.lift hb e he ≫ ψ = φa φ hb ≫ Wm le_rfl (by omega) e)

include hdegen in
lemma liftAny_comp_ψ {b : SimplexCategory} (hb : b.len ≤ n) (g : ⦋n + 1⦌ ⟶ b) :
    D.liftAny hb g ≫ ψ = φa φ hb ≫ Wm le_rfl (by omega) g := by
  rw [liftAny, Category.assoc, hdegen, ← Category.assoc, φa_nat, Category.assoc, ← Wm_comp,
    image.fac]

include hface hdegen in
lemma endoMap_comp_ψ (g : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) :
    D.endoMap g ≫ ψ = ψ ≫ Wm le_rfl le_rfl g := by
  rcases endo_cases g with rfl | ⟨k, hk, e, he, β, rfl⟩
  · rw [endoMap_id, Category.id_comp]
    exact (Category.comp_id _).symm.trans (congrArg _ (W.map_id _).symm)
  · rw [D.endoMap_fac hk e, Category.assoc, Category.assoc, hdegen, Wm_comp le_rfl (by omega),
      ← Category.assoc ψ, hface, Category.assoc, Category.assoc]

include hface hdegen in
lemma mapE_compE {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n + 1) (g : ⦋a⦌ ⟶ ⦋b⦌) :
    D.mapE ha hb g ≫ D.compE φ ψ a ha = D.compE φ ψ b hb ≫ Wm ha hb g := by
  rcases Nat.lt_or_ge n a with ha' | ha' <;> rcases Nat.lt_or_ge n b with hb' | hb'
  · obtain rfl : a = n + 1 := by omega
    obtain rfl : b = n + 1 := by omega
    rw [mapE_TT, compE_top, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, endoMap_comp_ψ _ _ _ hface hdegen, Category.assoc]
  · obtain rfl : a = n + 1 := by omega
    rw [mapE_TL _ hb', compE_top, compE_low _ _ _ hb', Category.assoc, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, liftAny_comp_ψ _ _ _ hdegen,
      Category.assoc]
  · obtain rfl : b = n + 1 := by omega
    rw [mapE_LT _ ha', compE_top, compE_low _ _ _ ha', Category.assoc, Category.assoc,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc,
      hface]
  · rw [mapE_LL _ ha' hb', compE_low _ _ _ ha', compE_low _ _ _ hb', Category.assoc,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, φa_nat,
      Category.assoc]

/-- **The extension of a map** to the one-step extension, given compatibility of the new
component with faces and degeneracies. -/
noncomputable def extendHom : D.extend ⟶ W where
  app x := D.compE φ ψ x.unop.obj.len x.unop.property
  naturality {x y} f := D.mapE_compE φ ψ hface hdegen y.unop.property x.unop.property f.unop.hom

lemma extendHom_app_low {a : ℕ} (h : a ≤ n) :
    (D.extendHom φ ψ hface hdegen).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) =
      eqToHom (D.objE_low h) ≫ φ.app (op ⟨⦋a⦌, h⟩) :=
  D.compE_low φ ψ h

lemma extendHom_app_top :
    (D.extendHom φ ψ hface hdegen).app (op ⟨⦋n + 1⦌, le_rfl⟩) =
      eqToHom D.extend_obj_top ≫ ψ :=
  D.compE_top φ ψ

/-- The extended map restricts to `φ`. -/
lemma trunc_map_extendHom :
    (SimplicialObject.Truncated.trunc C (n + 1) n (by omega)).map
      (D.extendHom φ ψ hface hdegen) = eqToHom D.trunc_extend ≫ φ := by
  ext x
  obtain ⟨⟨⟨a⟩, ha⟩⟩ := x
  rw [NatTrans.comp_app, eqToHom_app]
  exact D.extendHom_app_low φ ψ hface hdegen ha

end hom

end Data

end OneStep

end StableAdams.EtaleHomotopyType
