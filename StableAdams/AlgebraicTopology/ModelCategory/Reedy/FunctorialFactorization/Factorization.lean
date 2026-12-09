


module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.TruncationTower
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingSlice
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DegreeExtension
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Reedy factorizations, degree by degree

Fix `f : F → G` and a factorization `F → H → G` below degree `n`. For `x` of degree `n` put
`A_x = F_x ⊔_{L_x F} L_x H` and `B_x = G_x ×_{M_x G} M_x H`, with the canonical map
`a_x : A_x → B_x` (`(f_x, M_x i ∘ m_x^F)` on `F_x`, `(ℓ_x^G ∘ L_x p, κ_x^H)` on `L_x H`). Factoring
`a_x = q_x j_x` with chosen base data gives extension data for `H` (with `ℓ = j_x ∘ inr`,
`m = pr₂ ∘ q_x`), and the factorization extends to degree `n` with `λ_x(i) = j_x`, `μ_x(p) = q_x`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] {r : ReedyStructure W₁ W₂ ℕ}

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

namespace Glue

variable {n : ℕ} {H : (lt r n).FullSubcategory ⥤ C} (D : ExtData r H)

lemma extend_map_inv {y z : (le r n).FullSubcategory} (i : y ⟶ z) (hi : W₁ i.hom) :
    (extend r D).map i = invPart D i.hom hi y.property := by
  rw [extend_map D i ⟨z.obj, i.hom, 𝟙 _, Category.comp_id _, hi, W₂.id_mem _⟩, mapOf]
  dsimp only
  rw [dirPart_id, Category.comp_id]

lemma extend_map_dir {z y : (le r n).FullSubcategory} (p : z ⟶ y) (hp : W₂ p.hom) :
    (extend r D).map p = dirPart D p.hom hp y.property := by
  rw [extend_map D p ⟨z.obj, 𝟙 _, p.hom, Category.id_comp _, W₁.id_mem _, hp⟩, mapOf]
  dsimp only
  rw [invPart_id, Category.id_comp]

end Glue

variable (r) in
/-- **Naturality from pure arrows**: components natural for inverse and direct arrows of `R_{≤n}`
form a natural transformation. -/
def natTransOfPure {n : ℕ} {G G' : (le r n).FullSubcategory ⥤ C} (app : ∀ y, G.obj y ⟶ G'.obj y)
    (hinv : ∀ {y z : (le r n).FullSubcategory} (i : y ⟶ z), W₁ i.hom →
      G.map i ≫ app z = app y ≫ G'.map i)
    (hdir : ∀ {z y : (le r n).FullSubcategory} (p : z ⟶ y), W₂ p.hom →
      G.map p ≫ app y = app z ≫ G'.map p) : G ⟶ G' where
  app := app
  naturality y y' f := by
    let fac := r.mapFactorizationData f.hom
    have hf : f = (ObjectProperty.homMk fac.i : y ⟶ ⟨fac.Z, le_trans (r.le₁ _ fac.hi) y.property⟩) ≫
        ObjectProperty.homMk fac.p := by ext; exact fac.fac.symm
    rw [hf, G.map_comp, G'.map_comp, Category.assoc, hdir _ fac.hp, reassoc_of% (hinv _ fac.hi)]

namespace Factorization

variable {F G : R ⥤ C} (f : F ⟶ G)

variable (r) in
/-- A factorization of `f` below degree `n`. -/
structure Stage (n : ℕ) where
  H : (lt r n).FullSubcategory ⥤ C
  i : restr r F n ⟶ H
  p : H ⟶ restr r G n
  fac : i ≫ p = Functor.whiskerLeft (lt r n).ι f

variable {f} {n : ℕ} (S : Stage r f n)

section Local

variable {x : R} (hx : r.deg x = n)

/-- `A_x = F_x ⊔_{L_x F} L_x H`. -/
noncomputable abbrev A := pushout (latchMapAt r F hx.le) (latchingMap r S.i hx.le)

/-- `B_x = G_x ×_{M_x G} M_x H`. -/
noncomputable abbrev B := pullback (matchMapAt r G hx.le) (matchingMap r S.p hx.le)

lemma latchingMap_fac : latchingMap r S.i hx.le ≫ latchingMap r S.p hx.le =
    latchingMap r (Functor.whiskerLeft (lt r n).ι f) hx.le := by
  rw [← latchingMap_comp, S.fac]

lemma matchingMap_fac : matchingMap r S.i hx.le ≫ matchingMap r S.p hx.le =
    matchingMap r (Functor.whiskerLeft (lt r n).ι f) hx.le := by
  rw [← matchingMap_comp, S.fac]

/-- The component of `a_x` on `F_x`. -/
noncomputable def a₁ : F.obj x ⟶ B S hx :=
  pullback.lift (f.app x) (matchMapAt r F hx.le ≫ matchingMap r S.i hx.le) (by
    rw [matchMapAt_comm r f, Category.assoc, matchingMap_fac S hx])

/-- The component of `a_x` on `L_x H`. -/
noncomputable def a₂ : latching r S.H hx.le ⟶ B S hx :=
  pullback.lift (latchingMap r S.p hx.le ≫ latchMapAt r G hx.le) (kappa r S.H hx.le) (by
    rw [Category.assoc, latchMapAt_matchMapAt, kappa_natural])

/-- The canonical map `a_x : A_x → B_x`. -/
noncomputable def a : A S hx ⟶ B S hx :=
  pushout.desc (a₁ S hx) (a₂ S hx) (by
    refine pullback.hom_ext ?_ ?_
    · simp only [a₁, a₂, Category.assoc, pullback.lift_fst]
      rw [latchMapAt_comm r f, ← latchingMap_fac S hx, Category.assoc]
    · simp only [a₁, a₂, Category.assoc, pullback.lift_snd]
      rw [reassoc_of% (latchMapAt_matchMapAt r F hx.le), kappa_natural])

@[reassoc (attr := simp)]
lemma inl_a_fst : pushout.inl _ _ ≫ a S hx ≫ pullback.fst _ _ = f.app x := by
  rw [a, pushout.inl_desc_assoc, a₁, pullback.lift_fst]

@[reassoc (attr := simp)]
lemma inl_a_snd : pushout.inl _ _ ≫ a S hx ≫ pullback.snd _ _ =
    matchMapAt r F hx.le ≫ matchingMap r S.i hx.le := by
  rw [a, pushout.inl_desc_assoc, a₁, pullback.lift_snd]

@[reassoc (attr := simp)]
lemma inr_a_fst : pushout.inr _ _ ≫ a S hx ≫ pullback.fst _ _ =
    latchingMap r S.p hx.le ≫ latchMapAt r G hx.le := by
  rw [a, pushout.inr_desc_assoc, a₂, pullback.lift_fst]

@[reassoc (attr := simp)]
lemma inr_a_snd : pushout.inr _ _ ≫ a S hx ≫ pullback.snd _ _ = kappa r S.H hx.le := by
  rw [a, pushout.inr_desc_assoc, a₂, pullback.lift_snd]

end Local

variable (L Q : MorphismProperty C) (fd : FactorizationData L Q)

/-- The extension data obtained by factoring every `a_x`. -/
noncomputable abbrev data : ExtData r S.H := fun x =>
  { obj := (fd (a S x.2)).Z
    ℓ := pushout.inr _ _ ≫ (fd (a S x.2)).i
    m := (fd (a S x.2)).p ≫ pullback.snd _ _
    fac := by
      rw [Category.assoc, (fd (a S x.2)).fac_assoc, inr_a_snd] }

/-- The factor object at a degree-`n` object. -/
noncomputable abbrev Z (x : {x : R // r.deg x = n}) : C := (fd (a S x.2)).Z

/-- The new left map at a degree-`n` object, `F_x → A_x → Z_x`. -/
noncomputable def φ (x : {x : R // r.deg x = n}) : F.obj x.1 ⟶ Z S L Q fd x :=
  pushout.inl _ _ ≫ (fd (a S x.2)).i

/-- The new right map at a degree-`n` object, `Z_x → B_x → G_x`. -/
noncomputable def ψ (x : {x : R // r.deg x = n}) : Z S L Q fd x ⟶ G.obj x.1 :=
  (fd (a S x.2)).p ≫ pullback.fst _ _

open Glue in
/-- Components of the extended left map `F → H'` on `R_{≤n}`. -/
noncomputable def iApp (y : (le r n).FullSubcategory) :
    ((le r n).ι ⋙ F).obj y ⟶ (extend r (data S L Q fd)).obj y :=
  if h : r.deg y.obj < n then S.i.app ⟨y.obj, h⟩ ≫ eqToHom (Xo_lt (data S L Q fd) y.property h).symm
  else φ S L Q fd ⟨y.obj, by have := y.property; omega⟩ ≫
    eqToHom (Xo_eq (data S L Q fd) y.property (by have := y.property; omega)).symm

open Glue in
/-- Components of the extended right map `H' → G` on `R_{≤n}`. -/
noncomputable def pApp (y : (le r n).FullSubcategory) :
    (extend r (data S L Q fd)).obj y ⟶ ((le r n).ι ⋙ G).obj y :=
  if h : r.deg y.obj < n then eqToHom (Xo_lt (data S L Q fd) y.property h) ≫ S.p.app ⟨y.obj, h⟩
  else eqToHom (Xo_eq (data S L Q fd) y.property (by have := y.property; omega)) ≫
    ψ S L Q fd ⟨y.obj, by have := y.property; omega⟩

open Glue in
lemma iApp_lt (y : (le r n).FullSubcategory) (h : r.deg y.obj < n) :
    iApp S L Q fd y = S.i.app ⟨y.obj, h⟩ ≫ eqToHom (Xo_lt (data S L Q fd) y.property h).symm :=
  dite_eq_left h

open Glue in
lemma iApp_eq (y : (le r n).FullSubcategory) (h : r.deg y.obj = n) :
    iApp S L Q fd y = φ S L Q fd ⟨y.obj, h⟩ ≫ eqToHom (Xo_eq (data S L Q fd) y.property h).symm :=
  dite_eq_right (by omega)

open Glue in
lemma pApp_lt (y : (le r n).FullSubcategory) (h : r.deg y.obj < n) :
    pApp S L Q fd y = eqToHom (Xo_lt (data S L Q fd) y.property h) ≫ S.p.app ⟨y.obj, h⟩ :=
  dite_eq_left h

open Glue in
lemma pApp_eq (y : (le r n).FullSubcategory) (h : r.deg y.obj = n) :
    pApp S L Q fd y = eqToHom (Xo_eq (data S L Q fd) y.property h) ≫ ψ S L Q fd ⟨y.obj, h⟩ :=
  dite_eq_right (by omega)

lemma φ_m (x : {x : R // r.deg x = n}) :
    φ S L Q fd x ≫ (data S L Q fd x).m = matchMapAt r F x.2.le ≫ matchingMap r S.i x.2.le := by
  change (pushout.inl _ _ ≫ (fd (a S x.2)).i) ≫ (fd (a S x.2)).p ≫ pullback.snd _ _ = _
  rw [Category.assoc, (fd (a S x.2)).fac_assoc, inl_a_snd]

lemma ℓ_ψ (x : {x : R // r.deg x = n}) :
    (data S L Q fd x).ℓ ≫ ψ S L Q fd x = latchingMap r S.p x.2.le ≫ latchMapAt r G x.2.le := by
  change (pushout.inr _ _ ≫ (fd (a S x.2)).i) ≫ (fd (a S x.2)).p ≫ pullback.fst _ _ = _
  rw [Category.assoc, (fd (a S x.2)).fac_assoc, inr_a_fst]

lemma φ_ψ (x : {x : R // r.deg x = n}) : φ S L Q fd x ≫ ψ S L Q fd x = f.app x.1 := by
  change (pushout.inl _ _ ≫ (fd (a S x.2)).i) ≫ (fd (a S x.2)).p ≫ pullback.fst _ _ = _
  rw [Category.assoc, (fd (a S x.2)).fac_assoc, inl_a_fst]

lemma latch_φ (x : {x : R // r.deg x = n}) :
    latchMapAt r F x.2.le ≫ φ S L Q fd x = latchingMap r S.i x.2.le ≫ (data S L Q fd x).ℓ := by
  change latchMapAt r F x.2.le ≫ pushout.inl _ _ ≫ _ = latchingMap r S.i x.2.le ≫ pushout.inr _ _ ≫ _
  rw [pushout.condition_assoc]

lemma m_match (x : {x : R // r.deg x = n}) :
    (data S L Q fd x).m ≫ matchingMap r S.p x.2.le = ψ S L Q fd x ≫ matchMapAt r G x.2.le := by
  change ((fd (a S x.2)).p ≫ pullback.snd _ _) ≫ _ = ((fd (a S x.2)).p ≫ pullback.fst _ _) ≫ _
  rw [Category.assoc, Category.assoc, pullback.condition]

open Glue in
/-- The extended left map. -/
noncomputable def iExt : (le r n).ι ⋙ F ⟶ extend r (data S L Q fd) :=
  natTransOfPure r (iApp S L Q fd)
    (fun {y z} i hi => by
      have hzy := r.le₁ _ hi
      have hy := y.property
      rw [extend_map_inv _ i hi]
      by_cases hy' : r.deg y.obj < n
      · rw [iApp_lt _ _ _ _ y hy', iApp_lt _ _ _ _ z (by omega), invPart_lt _ _ _ _ hy']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc, ← Category.assoc]
        exact (S.i.naturality (X := ⟨y.obj, hy'⟩) (Y := ⟨z.obj, by omega⟩)
          (ObjectProperty.homMk i.hom)) =≫ _
      · by_cases hz : r.deg z.obj < n
        · rw [iApp_eq _ _ _ _ y (by omega), iApp_lt _ _ _ _ z hz, invPart_eq _ _ _ _ (by omega) hz]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [reassoc_of% (φ_m S L Q fd ⟨y.obj, by omega⟩), matchingMap_matchπ_assoc,
            matchMapAt_matchπ_assoc]
          rfl
        · have hid := r.identities_of_prop₁_of_eq hi (by omega)
          obtain ⟨y, hy⟩ := y
          obtain ⟨z, hz⟩ := z
          obtain ⟨i⟩ := i
          dsimp only at hid
          cases hid
          rw [invPart_id]
          erw [CategoryTheory.Functor.map_id]
          simp)
    (fun {z y} p hp => by
      have hzy := r.le₂ _ hp
      have hy := y.property
      rw [extend_map_dir _ p hp]
      by_cases hy' : r.deg y.obj < n
      · rw [iApp_lt _ _ _ _ y hy', iApp_lt _ _ _ _ z (by omega), dirPart_lt _ _ _ _ hy']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc, ← Category.assoc]
        exact (S.i.naturality (X := ⟨z.obj, by omega⟩) (Y := ⟨y.obj, hy'⟩)
          (ObjectProperty.homMk p.hom)) =≫ _
      · by_cases hz : r.deg z.obj < n
        · rw [iApp_eq _ _ _ _ y (by omega), iApp_lt _ _ _ _ z hz, dirPart_eq _ _ _ _ (by omega) hz]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have h₁ := latchι_latchMapAt r F (le_of_eq (by omega : r.deg y.obj = n))
            ⟨z.obj, p.hom, hp, not_identities_of_deg_ne r (show r.deg z.obj ≠ r.deg y.obj by omega)⟩
          change F.map p.hom ≫ _ = _
          rw [← h₁, Category.assoc, reassoc_of% (latch_φ S L Q fd ⟨y.obj, by omega⟩),
            latchι_latchingMap_assoc]
        · have hid := r.identities_of_prop₂_of_eq hp (by omega)
          obtain ⟨y, hy⟩ := y
          obtain ⟨z, hz⟩ := z
          obtain ⟨p⟩ := p
          dsimp only at hid
          cases hid
          rw [dirPart_id]
          erw [CategoryTheory.Functor.map_id]
          simp)

open Glue in
/-- The extended right map. -/
noncomputable def pExt : extend r (data S L Q fd) ⟶ (le r n).ι ⋙ G :=
  natTransOfPure r (pApp S L Q fd)
    (fun {y z} i hi => by
      have hzy := r.le₁ _ hi
      have hy := y.property
      rw [extend_map_inv _ i hi]
      by_cases hy' : r.deg y.obj < n
      · rw [pApp_lt _ _ _ _ y hy', pApp_lt _ _ _ _ z (by omega), invPart_lt _ _ _ _ hy']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        congr 1
        exact (S.p.naturality (X := ⟨y.obj, hy'⟩) (Y := ⟨z.obj, by omega⟩)
          (ObjectProperty.homMk i.hom))
      · by_cases hz : r.deg z.obj < n
        · rw [pApp_eq _ _ _ _ y (by omega), pApp_lt _ _ _ _ z hz, invPart_eq _ _ _ _ (by omega) hz]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          congr 1
          have h₁ := matchMapAt_matchπ r G (le_of_eq (by omega : r.deg y.obj = n))
            ⟨z.obj, i.hom, hi, not_identities_of_deg_ne r (show r.deg y.obj ≠ r.deg z.obj by omega)⟩
          change _ = _ ≫ G.map i.hom
          rw [← h₁, ← reassoc_of% (m_match S L Q fd ⟨y.obj, by omega⟩), matchingMap_matchπ]
        · have hid := r.identities_of_prop₁_of_eq hi (by omega)
          obtain ⟨y, hy⟩ := y
          obtain ⟨z, hz⟩ := z
          obtain ⟨i⟩ := i
          dsimp only at hid
          cases hid
          rw [invPart_id]
          erw [CategoryTheory.Functor.map_id]
          simp)
    (fun {z y} p hp => by
      have hzy := r.le₂ _ hp
      have hy := y.property
      rw [extend_map_dir _ p hp]
      by_cases hy' : r.deg y.obj < n
      · rw [pApp_lt _ _ _ _ y hy', pApp_lt _ _ _ _ z (by omega), dirPart_lt _ _ _ _ hy']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        congr 1
        exact (S.p.naturality (X := ⟨z.obj, by omega⟩) (Y := ⟨y.obj, hy'⟩)
          (ObjectProperty.homMk p.hom))
      · by_cases hz : r.deg z.obj < n
        · rw [pApp_eq _ _ _ _ y (by omega), pApp_lt _ _ _ _ z hz, dirPart_eq _ _ _ _ (by omega) hz]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          congr 1
          have h₂ := ℓ_ψ S L Q fd ⟨y.obj, by omega⟩
          simp only [Category.assoc] at h₂
          rw [h₂, latchι_latchingMap_assoc, latchι_latchMapAt]
          rfl
        · have hid := r.identities_of_prop₂_of_eq hp (by omega)
          obtain ⟨y, hy⟩ := y
          obtain ⟨z, hz⟩ := z
          obtain ⟨p⟩ := p
          dsimp only at hid
          cases hid
          rw [dirPart_id]
          erw [CategoryTheory.Functor.map_id]
          simp)

lemma iExt_pExt : iExt S L Q fd ≫ pExt S L Q fd = Functor.whiskerLeft (le r n).ι f := by
  ext y
  change iApp S L Q fd y ≫ pApp S L Q fd y = f.app y.obj
  by_cases h : r.deg y.obj < n
  · rw [iApp_lt _ _ _ _ y h, pApp_lt _ _ _ _ y h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact NatTrans.congr_app S.fac ⟨y.obj, h⟩
  · rw [iApp_eq _ _ _ _ y (by have := y.property; omega), pApp_eq _ _ _ _ y (by have := y.property; omega)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact φ_ψ S L Q fd _

variable (r) in
lemma lt_succ_le (n : ℕ) : lt r (n + 1) ≤ le r n := fun _ (h : r.deg _ < n + 1) =>
  (Nat.lt_succ_iff.mp h : r.deg _ ≤ n)

/-- **The next stage**: the factorization extended over degree `n`. -/
noncomputable def step : Stage r f (n + 1) where
  H := ObjectProperty.ιOfLE (lt_succ_le r n) ⋙ Glue.extend r (data S L Q fd)
  i := Functor.whiskerLeft (ObjectProperty.ιOfLE (lt_succ_le r n)) (iExt S L Q fd)
  p := Functor.whiskerLeft (ObjectProperty.ιOfLE (lt_succ_le r n)) (pExt S L Q fd)
  fac := by
    ext y
    exact NatTrans.congr_app (iExt_pExt S L Q fd) ((ObjectProperty.ιOfLE (lt_succ_le r n)).obj y)

lemma step_compat :
    ObjectProperty.ιOfLE (lt_mono r (Nat.le_succ n)) ⋙ (step S L Q fd).H = S.H :=
  Glue.extend_restrict (data S L Q fd)

lemma step_i_app (y : R) (hy : r.deg y < n) :
    (step S L Q fd).i.app ⟨y, Nat.lt_succ_of_lt hy⟩ = S.i.app ⟨y, hy⟩ ≫
      eqToHom (Functor.congr_obj (step_compat S L Q fd) ⟨y, hy⟩).symm :=
  iApp_lt S L Q fd ⟨y, hy.le⟩ hy

lemma step_p_app (y : R) (hy : r.deg y < n) :
    (step S L Q fd).p.app ⟨y, Nat.lt_succ_of_lt hy⟩ =
      eqToHom (Functor.congr_obj (step_compat S L Q fd) ⟨y, hy⟩) ≫ S.p.app ⟨y, hy⟩ :=
  pApp_lt S L Q fd ⟨y, hy.le⟩ hy

variable (f) in
/-- The empty stage. -/
def stage0 : Stage r f 0 where
  H := restr r F 0
  i := 𝟙 _
  p := Functor.whiskerLeft (lt r 0).ι f
  fac := Category.id_comp _

variable (f) in
/-- All stages. -/
noncomputable def stages : ∀ n, Stage r f n
  | 0 => stage0 f
  | n + 1 => step (stages n) L Q fd

variable (f) in
/-- The tower of stages. -/
noncomputable abbrev tower : Tower (C := C) r where
  H n := (stages f L Q fd n).H
  compat n := step_compat (stages f L Q fd n) L Q fd

lemma stages_i_app {m N : ℕ} (h : m ≤ N) (y : R) (hy : r.deg y < m) :
    (stages f L Q fd N).i.app ⟨y, lt_of_lt_of_le hy h⟩ =
      (stages f L Q fd m).i.app ⟨y, hy⟩ ≫ eqToHom ((tower f L Q fd).objEq h y hy).symm := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    change (step (stages f L Q fd N) L Q fd).i.app _ = _
    rw [step_i_app _ _ _ _ y (lt_of_lt_of_le hy hmN), ih]
    simp only [Category.assoc, eqToHom_trans]
    rfl

lemma stages_p_app {m N : ℕ} (h : m ≤ N) (y : R) (hy : r.deg y < m) :
    (stages f L Q fd N).p.app ⟨y, lt_of_lt_of_le hy h⟩ =
      eqToHom ((tower f L Q fd).objEq h y hy) ≫ (stages f L Q fd m).p.app ⟨y, hy⟩ := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    change (step (stages f L Q fd N) L Q fd).p.app _ = _
    rw [step_p_app _ _ _ _ y (lt_of_lt_of_le hy hmN), ih]
    simp only [eqToHom_trans_assoc]
    rfl

variable (r f) in
/-- The glued middle object. -/
noncomputable abbrev Hinf : R ⥤ C := (tower (r := r) f L Q fd).glue

lemma stage_i_top {N : ℕ} (x : R) (hx : r.deg x < N) :
    (stages f L Q fd (r.deg x + 1)).i.app ⟨x, Nat.lt_succ_self _⟩ =
      (stages f L Q fd N).i.app ⟨x, hx⟩ ≫ eqToHom ((tower f L Q fd).objEq' x hx) := by
  rw [stages_i_app (f := f) L Q fd (Nat.succ_le_of_lt hx) x (Nat.lt_succ_self _)]
  simp

lemma stage_p_top {N : ℕ} (x : R) (hx : r.deg x < N) :
    (stages f L Q fd (r.deg x + 1)).p.app ⟨x, Nat.lt_succ_self _⟩ =
      eqToHom ((tower f L Q fd).objEq' x hx).symm ≫ (stages f L Q fd N).p.app ⟨x, hx⟩ := by
  rw [stages_p_app (f := f) L Q fd (Nat.succ_le_of_lt hx) x (Nat.lt_succ_self _)]
  simp

lemma i_natural_aux {x y : R} (g : x ⟶ y) {N : ℕ} (hx : r.deg x < N) (hy : r.deg y < N) :
    F.map g ≫ (stages f L Q fd (r.deg y + 1)).i.app ⟨y, Nat.lt_succ_self _⟩ =
      (stages f L Q fd (r.deg x + 1)).i.app ⟨x, Nat.lt_succ_self _⟩ ≫ (tower f L Q fd).mapAt N hx hy g := by
  rw [Tower.mapAt, stage_i_top L Q fd x hx, stage_i_top L Q fd y hy]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc]
  exact (stages f L Q fd N).i.naturality (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩) (ObjectProperty.homMk g) =≫ _

lemma p_natural_aux {x y : R} (g : x ⟶ y) {N : ℕ} (hx : r.deg x < N) (hy : r.deg y < N) :
    (tower f L Q fd).mapAt N hx hy g ≫ (stages f L Q fd (r.deg y + 1)).p.app ⟨y, Nat.lt_succ_self _⟩ =
      (stages f L Q fd (r.deg x + 1)).p.app ⟨x, Nat.lt_succ_self _⟩ ≫ G.map g := by
  rw [Tower.mapAt, stage_p_top L Q fd x hx, stage_p_top L Q fd y hy]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  exact (stages f L Q fd N).p.naturality (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩) (ObjectProperty.homMk g)

variable (r f) in
/-- The glued left map `F → H`. -/
noncomputable def iInf : F ⟶ Hinf r f L Q fd where
  app x := (stages f L Q fd (r.deg x + 1)).i.app ⟨x, Nat.lt_succ_self _⟩
  naturality _ _ g := i_natural_aux L Q fd g _ _

variable (r f) in
/-- The glued right map `H → G`. -/
noncomputable def pInf : Hinf r f L Q fd ⟶ G where
  app x := (stages f L Q fd (r.deg x + 1)).p.app ⟨x, Nat.lt_succ_self _⟩
  naturality _ _ g := p_natural_aux L Q fd g _ _

lemma iInf_pInf : iInf r f L Q fd ≫ pInf r f L Q fd = f :=
  NatTrans.ext (funext fun x => NatTrans.congr_app (stages f L Q fd (r.deg x + 1)).fac ⟨x, _⟩)

section Transport

variable {n : ℕ} {x : R} (hx : r.deg x ≤ n) {K₁ K₂ : (lt r n).FullSubcategory ⥤ C} (h : K₁ = K₂)

lemma latchι_eqToHom (a : LatchObj W₂ x) :
    latchι r K₁ hx a ≫ eqToHom (congrArg (fun K => latching r K hx) h) =
      eqToHom (Functor.congr_obj h _) ≫ latchι r K₂ hx a := by
  subst h; simp

lemma eqToHom_matchπ (b : MatchObj W₁ x) :
    eqToHom (congrArg (fun K => matching r K hx) h) ≫ matchπ r K₂ hx b =
      matchπ r K₁ hx b ≫ eqToHom (Functor.congr_obj h _) := by
  subst h; simp

lemma latchingMap_comp_eqToHom {K : (lt r n).FullSubcategory ⥤ C} (α : K ⟶ K₁) :
    latchingMap r (α ≫ eqToHom h) hx =
      latchingMap r α hx ≫ eqToHom (congrArg (fun K => latching r K hx) h) := by
  subst h; simp

lemma matchingMap_eqToHom_comp {K : (lt r n).FullSubcategory ⥤ C} (α : K₂ ⟶ K) :
    matchingMap r (eqToHom h ≫ α) hx =
      eqToHom (congrArg (fun K => matching r K hx) h) ≫ matchingMap r α hx := by
  subst h; simp

end Transport

variable (x : R)

lemma hR : (lt r (r.deg x)).ι ⋙ Hinf r f L Q fd = (stages f L Q fd (r.deg x)).H :=
  (tower f L Q fd).glue_restrict (r.deg x)

lemma whisker_iInf : Functor.whiskerLeft (lt r (r.deg x)).ι (iInf r f L Q fd) =
    (stages f L Q fd (r.deg x)).i ≫ eqToHom (hR L Q fd x).symm := by
  ext y
  change (stages f L Q fd (r.deg y.obj + 1)).i.app ⟨y.obj, _⟩ = _
  rw [stage_i_top L Q fd y.obj y.property]
  simp only [NatTrans.comp_app, eqToHom_app]
  rfl

lemma whisker_pInf : Functor.whiskerLeft (lt r (r.deg x)).ι (pInf r f L Q fd) =
    eqToHom (hR L Q fd x) ≫ (stages f L Q fd (r.deg x)).p := by
  ext y
  change (stages f L Q fd (r.deg y.obj + 1)).p.app ⟨y.obj, _⟩ = _
  rw [stage_p_top L Q fd y.obj y.property]
  simp only [NatTrans.comp_app, eqToHom_app]
  rfl

lemma hZ : (Hinf r f L Q fd).obj x = (data (stages f L Q fd (r.deg x)) L Q fd ⟨x, rfl⟩).obj :=
  Glue.Xo_eq _ (le_refl _) rfl

lemma Hinf_map_dir (a : LatchObj W₂ x) :
    (Hinf r f L Q fd).map a.hom =
      eqToHom (Functor.congr_obj (hR L Q fd x) ⟨a.src, a.deg_lt⟩) ≫
        latchι r (stages f L Q fd (r.deg x)).H le_rfl a ≫
          (data (stages f L Q fd (r.deg x)) L Q fd ⟨x, rfl⟩).ℓ ≫ eqToHom (hZ L Q fd x).symm := by
  rw [(tower f L Q fd).glue_map (r.deg x + 1) (Nat.lt_succ_of_lt a.deg_lt) (Nat.lt_succ_self _),
    Tower.mapAt]
  change _ ≫ (Glue.extend r (data (stages f L Q fd (r.deg x)) L Q fd)).map
    (ObjectProperty.homMk a.hom : (⟨a.src, a.deg_lt.le⟩ : (le r (r.deg x)).FullSubcategory) ⟶
      ⟨x, le_refl _⟩) ≫ _ = _
  rw [Glue.extend_map_dir _ _ a.dir, Glue.dirPart_eq _ _ _ _ rfl a.deg_lt]
  erw [Category.comp_id, ← Category.assoc, eqToHom_trans]
  simp only [Category.assoc]
  rfl

lemma Hinf_map_inv (b : MatchObj W₁ x) :
    (Hinf r f L Q fd).map b.hom =
      eqToHom (hZ L Q fd x) ≫ (fd (a (stages f L Q fd (r.deg x)) (rfl : r.deg x = r.deg x))).p ≫
        pullback.snd _ _ ≫ matchπ r (stages f L Q fd (r.deg x)).H le_rfl b ≫
          eqToHom (Functor.congr_obj (hR L Q fd x) ⟨b.tgt, b.deg_lt⟩).symm := by
  rw [(tower f L Q fd).glue_map (r.deg x + 1) (Nat.lt_succ_self _) (Nat.lt_succ_of_lt b.deg_lt),
    Tower.mapAt]
  change _ ≫ (Glue.extend r (data (stages f L Q fd (r.deg x)) L Q fd)).map
    (ObjectProperty.homMk b.hom : (⟨x, le_refl _⟩ : (le r (r.deg x)).FullSubcategory) ⟶
      ⟨b.tgt, b.deg_lt.le⟩) ≫ _ = _
  rw [Glue.extend_map_inv _ _ b.inv, Glue.invPart_eq _ _ _ _ rfl b.deg_lt]
  erw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]
  rfl

lemma latchMap_Hinf : latchMapAt r (Hinf r f L Q fd) (le_refl (r.deg x)) =
    eqToHom (congrArg (fun K => latching r K le_rfl) (hR L Q fd x)) ≫
      (data (stages f L Q fd (r.deg x)) L Q fd ⟨x, rfl⟩).ℓ ≫ eqToHom (hZ L Q fd x).symm := by
  refine latching_hom_ext r _ le_rfl fun a => ?_
  rw [latchι_latchMapAt, Hinf_map_dir]
  conv_rhs => rw [← Category.assoc, latchι_eqToHom (le_refl _) (hR L Q fd x) a]
  simp only [Category.assoc]

lemma matchMap_Hinf : matchMapAt r (Hinf r f L Q fd) (le_refl (r.deg x)) =
    eqToHom (hZ L Q fd x) ≫ (fd (a (stages f L Q fd (r.deg x)) (rfl : r.deg x = r.deg x))).p ≫
      pullback.snd _ _ ≫ eqToHom (congrArg (fun K => matching r K le_rfl) (hR L Q fd x)).symm := by
  refine matching_hom_ext r _ le_rfl fun b => ?_
  rw [matchMapAt_matchπ, Hinf_map_inv]
  simp only [Category.assoc]
  rw [eqToHom_matchπ (le_refl _) (hR L Q fd x).symm b]

/-- **`λ_x(i)` is the chosen left factor `j_x`.** -/
noncomputable def relLatchIso :
    Arrow.mk (fd (a (stages f L Q fd (r.deg x)) (rfl : r.deg x = r.deg x))).i ≅
      Arrow.mk (relLatch r (iInf r f L Q fd) x) :=
  Arrow.isoMk (f := Arrow.mk (fd (a (stages f L Q fd (r.deg x)) (rfl : r.deg x = r.deg x))).i)
    (g := Arrow.mk (relLatch r (iInf r f L Q fd) x))
    (pushoutIso (Iso.refl _) (eqToIso (congrArg (fun K => latching r K le_rfl) (hR L Q fd x)).symm)
      (Category.id_comp _) (by
        rw [Iso.refl_hom, Category.id_comp, eqToIso.hom]
        change latchingMap r (Functor.whiskerLeft (lt r (r.deg x)).ι (iInf r f L Q fd)) le_rfl = _
        rw [whisker_iInf, latchingMap_comp_eqToHom]))
    (eqToIso (hZ L Q fd x).symm) (by
      dsimp only [Arrow.mk_hom, eqToIso.hom]
      refine pushout.hom_ext ?_ ?_
      · rw [pushoutIso, pushout.inl_desc_assoc]
        erw [inl_relLatchAt]
        change (step (stages f L Q fd (r.deg x)) L Q fd).i.app ⟨x, _⟩ = _
        change iApp (stages f L Q fd (r.deg x)) L Q fd ⟨x, le_refl _⟩ = _
        rw [iApp_eq _ _ _ _ _ rfl, φ, Category.assoc]
        rfl
      · rw [pushoutIso, pushout.inr_desc_assoc, Category.assoc]
        erw [inr_relLatchAt]
        rw [latchMap_Hinf, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Category.assoc])

/-- **`μ_x(p)` is the chosen right factor `q_x`.** -/
noncomputable def relMatchIso :
    Arrow.mk (fd (a (stages f L Q fd (r.deg x)) (rfl : r.deg x = r.deg x))).p ≅
      Arrow.mk (relMatch r (pInf r f L Q fd) x) :=
  Arrow.isoMk (f := Arrow.mk (fd (a (stages f L Q fd (r.deg x)) (rfl : r.deg x = r.deg x))).p)
    (g := Arrow.mk (relMatch r (pInf r f L Q fd) x))
    (eqToIso (hZ L Q fd x).symm)
    (pullbackIso (Iso.refl _) (eqToIso (congrArg (fun K => matching r K le_rfl) (hR L Q fd x)).symm)
      (Category.comp_id _) (by
        rw [Iso.refl_hom, Category.comp_id, eqToIso.hom]
        change _ = _ ≫ matchingMap r (Functor.whiskerLeft (lt r (r.deg x)).ι (pInf r f L Q fd)) le_rfl
        rw [whisker_pInf, matchingMap_eqToHom_comp, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]))
    (by
      dsimp only [Arrow.mk_hom, eqToIso.hom]
      refine pullback.hom_ext ?_ ?_
      · rw [pullbackIso, Category.assoc, Category.assoc, pullback.lift_fst]
        erw [relMatchAt_fst]
        change _ ≫ (step (stages f L Q fd (r.deg x)) L Q fd).p.app ⟨x, _⟩ = _
        change _ ≫ pApp (stages f L Q fd (r.deg x)) L Q fd ⟨x, le_refl _⟩ = _
        rw [pApp_eq _ _ _ _ _ rfl]
        erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rfl
      · rw [pullbackIso, Category.assoc, Category.assoc, pullback.lift_snd]
        erw [relMatchAt_snd]
        rw [matchMap_Hinf]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToIso.hom])

end Factorization

variable (r) in
/-- **Reedy factorization.** Given chosen factorizations in `C` for a pair of classes `(L, Q)`
respecting isomorphisms, every map `f : F → G` of diagrams factors as `f = p ∘ i` with every
relative latching map `λ_x(i)` in `L` and every relative matching map `μ_x(p)` in `Q`. -/
theorem exists_reedyFactorization (L Q : MorphismProperty C) [L.RespectsIso] [Q.RespectsIso]
    (fd : FactorizationData L Q) {F G : R ⥤ C} (f : F ⟶ G) :
    ∃ (H : R ⥤ C) (i : F ⟶ H) (p : H ⟶ G), i ≫ p = f ∧ (∀ x, L (relLatch r i x)) ∧
      ∀ x, Q (relMatch r p x) :=
  ⟨_, _, _, Factorization.iInf_pInf L Q fd,
    fun x => (L.arrow_mk_iso_iff (Factorization.relLatchIso L Q fd x)).1 (fd _).hi,
    fun x => (Q.arrow_mk_iso_iff (Factorization.relMatchIso L Q fd x)).1 (fd _).hp⟩

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
