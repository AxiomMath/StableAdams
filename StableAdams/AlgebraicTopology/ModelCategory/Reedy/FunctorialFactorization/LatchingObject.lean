


module

public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Aesop.Main
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Truncations and relative latching/matching data

For a small category `R` with an ordinary Reedy structure `r` of degree `ℕ` (inverse class `W₁`,
direct class `W₂`) and a category `C` with small (co)limits:

* `R_{<n}`, `R_{≤n}` are the full degree truncations;
* the latching index `∂(R⁺↓x)` has the nonidentity direct maps `a : s → x` as objects and direct
  commuting triangles as arrows; the matching index `∂(x↓R⁻)` is dual;
* for `H : R_{<n} → C` and `deg x ≤ n`, `L_x H = colim_a H_s` and `M_x H = lim_b H_t`;
* for a full diagram `F`, `ℓ_x : L_x F → F_x`, `m_x : F_x → M_x F`; for `f : F → G`, the relative
  latching map `λ_x(f) : F_x ⊔_{L_x F} L_x G → G_x` and the relative matching map
  `μ_x(f) : F_x → G_x ×_{M_x G} M_x F`;
* the Reedy classes: `W_R` objectwise, `Cof_R` by `λ_x ∈ Cof`, `Fib_R` by `μ_x ∈ Fib`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

/-- The truncation `R_{<n}`. -/
abbrev lt (n : ℕ) : ObjectProperty R := fun x => r.deg x < n

/-- The truncation `R_{≤n}`. -/
abbrev le (n : ℕ) : ObjectProperty R := fun x => r.deg x ≤ n

variable (W₂) in
/-- Objects of the latching index `∂(R⁺↓x)`: nonidentity direct maps into `x`. -/
structure LatchObj (x : R) where
  src : R
  hom : src ⟶ x
  dir : W₂ hom
  ne : ¬ MorphismProperty.identities R hom

variable (W₁) in
/-- Objects of the matching index `∂(x↓R⁻)`: nonidentity inverse maps out of `x`. -/
structure MatchObj (x : R) where
  tgt : R
  hom : x ⟶ tgt
  inv : W₁ hom
  ne : ¬ MorphismProperty.identities R hom

variable {x : R}

/-- Arrows of the latching index: direct commuting triangles. -/
@[ext]
structure LatchHom (a b : LatchObj W₂ x) where
  hom : a.src ⟶ b.src
  dir : W₂ hom
  w : hom ≫ b.hom = a.hom

/-- Arrows of the matching index: inverse commuting triangles. -/
@[ext]
structure MatchHom (a b : MatchObj W₁ x) where
  hom : a.tgt ⟶ b.tgt
  inv : W₁ hom
  w : a.hom ≫ hom = b.hom

instance : SmallCategory (LatchObj W₂ x) where
  Hom := LatchHom
  id a := ⟨𝟙 _, W₂.id_mem _, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, W₂.comp_mem _ _ f.dir g.dir, by rw [Category.assoc, g.w, f.w]⟩

instance : SmallCategory (MatchObj W₁ x) where
  Hom := MatchHom
  id a := ⟨𝟙 _, W₁.id_mem _, Category.comp_id _⟩
  comp f g := ⟨f.hom ≫ g.hom, W₁.comp_mem _ _ f.inv g.inv, by rw [← Category.assoc, f.w, g.w]⟩

@[simp] lemma LatchObj.id_hom (a : LatchObj W₂ x) : LatchHom.hom (𝟙 a) = 𝟙 a.src := rfl
@[simp] lemma LatchObj.comp_hom {a b c : LatchObj W₂ x} (f : a ⟶ b) (g : b ⟶ c) :
    LatchHom.hom (f ≫ g) = f.hom ≫ g.hom := rfl
@[simp] lemma MatchObj.id_hom (a : MatchObj W₁ x) : MatchHom.hom (𝟙 a) = 𝟙 a.tgt := rfl
@[simp] lemma MatchObj.comp_hom {a b c : MatchObj W₁ x} (f : a ⟶ b) (g : b ⟶ c) :
    MatchHom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

@[ext] lemma LatchObj.hom_ext {a b : LatchObj W₂ x} {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  LatchHom.ext h
@[ext] lemma MatchObj.hom_ext {a b : MatchObj W₁ x} {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  MatchHom.ext h

variable {r}

lemma LatchObj.deg_lt (a : LatchObj W₂ x) : r.deg a.src < r.deg x := r.lt₂ _ a.dir a.ne

lemma MatchObj.deg_lt (b : MatchObj W₁ x) : r.deg b.tgt < r.deg x := r.lt₁ _ b.inv b.ne

variable (r)

/-- The latching diagram `∂(R⁺↓x) → R_{<n}` for `deg x ≤ n`. -/
@[simps]
def latchDiag {n : ℕ} (hx : r.deg x ≤ n) : LatchObj W₂ x ⥤ (lt r n).FullSubcategory where
  obj a := ⟨a.src, lt_of_lt_of_le a.deg_lt hx⟩
  map f := ObjectProperty.homMk f.hom

/-- The matching diagram `∂(x↓R⁻) → R_{<n}` for `deg x ≤ n`. -/
@[simps]
def matchDiag {n : ℕ} (hx : r.deg x ≤ n) : MatchObj W₁ x ⥤ (lt r n).FullSubcategory where
  obj b := ⟨b.tgt, lt_of_lt_of_le b.deg_lt hx⟩
  map g := ObjectProperty.homMk g.hom

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

section Lower

variable {n : ℕ} (H : (lt r n).FullSubcategory ⥤ C)

/-- The latching object `L_x H = colim_{a : s → x} H_s`. -/
noncomputable abbrev latching (hx : r.deg x ≤ n) : C := colimit (latchDiag r hx ⋙ H)

/-- The matching object `M_x H = lim_{b : x → t} H_t`. -/
noncomputable abbrev matching (hx : r.deg x ≤ n) : C := limit (matchDiag r hx ⋙ H)

/-- The latching structure map of `a : s → x`. -/
noncomputable def latchι (hx : r.deg x ≤ n) (a : LatchObj W₂ x) :
    H.obj ⟨a.src, lt_of_lt_of_le a.deg_lt hx⟩ ⟶ latching r H hx :=
  colimit.ι (latchDiag r hx ⋙ H) a

/-- The matching projection of `b : x → t`. -/
noncomputable def matchπ (hx : r.deg x ≤ n) (b : MatchObj W₁ x) :
    matching r H hx ⟶ H.obj ⟨b.tgt, lt_of_lt_of_le b.deg_lt hx⟩ :=
  limit.π (matchDiag r hx ⋙ H) b

/-- Latching objects are functorial in the lower diagram. -/
noncomputable def latchingMap {H H' : (lt r n).FullSubcategory ⥤ C} (α : H ⟶ H') (hx : r.deg x ≤ n) :
    latching r H hx ⟶ latching r H' hx :=
  colimMap (Functor.whiskerLeft (latchDiag r hx) α)

/-- Matching objects are functorial in the lower diagram. -/
noncomputable def matchingMap {H H' : (lt r n).FullSubcategory ⥤ C} (α : H ⟶ H') (hx : r.deg x ≤ n) :
    matching r H hx ⟶ matching r H' hx :=
  limMap (Functor.whiskerLeft (matchDiag r hx) α)

@[reassoc (attr := simp)]
lemma latchι_latchingMap {H H' : (lt r n).FullSubcategory ⥤ C} (α : H ⟶ H') (hx : r.deg x ≤ n)
    (a : LatchObj W₂ x) :
    latchι r H hx a ≫ latchingMap r α hx = α.app _ ≫ latchι r H' hx a :=
  ι_colimMap _ _

@[reassoc (attr := simp)]
lemma matchingMap_matchπ {H H' : (lt r n).FullSubcategory ⥤ C} (α : H ⟶ H') (hx : r.deg x ≤ n)
    (b : MatchObj W₁ x) :
    matchingMap r α hx ≫ matchπ r H' hx b = matchπ r H hx b ≫ α.app _ :=
  limMap_π _ _

@[ext]
lemma latching_hom_ext (hx : r.deg x ≤ n) {Y : C} {f g : latching r H hx ⟶ Y}
    (h : ∀ a, latchι r H hx a ≫ f = latchι r H hx a ≫ g) : f = g :=
  colimit.hom_ext h

@[ext]
lemma matching_hom_ext (hx : r.deg x ≤ n) {Y : C} {f g : Y ⟶ matching r H hx}
    (h : ∀ b, f ≫ matchπ r H hx b = g ≫ matchπ r H hx b) : f = g :=
  limit.hom_ext h

section Kappa

variable {x : R} (hx : r.deg x ≤ n)

/-- For a latching object `a`, the cone with components `H(b a)`. -/
@[simps]
def kappaCone (a : LatchObj W₂ x) : Cone (matchDiag r hx ⋙ H) where
  pt := H.obj ((latchDiag r hx).obj a)
  π :=
    { app := fun b => H.map (ObjectProperty.homMk (a.hom ≫ b.hom))
      naturality := fun b b' g => by
        simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map, Functor.comp_map,
          Category.id_comp, ← H.map_comp]
        congr 1
        ext
        change a.hom ≫ b'.hom = (a.hom ≫ b.hom) ≫ g.hom
        rw [Category.assoc, g.w] }

/-- The cocone with legs `lim_b H(b a)`. -/
@[simps]
noncomputable def kappaCocone : Cocone (latchDiag r hx ⋙ H) where
  pt := matching r H hx
  ι :=
    { app := fun a => limit.lift _ (kappaCone r H hx a)
      naturality := fun a a' f => by
        refine limit.hom_ext fun b => ?_
        change (H.map ((latchDiag r hx).map f) ≫ limit.lift _ (kappaCone r H hx a')) ≫ limit.π _ b =
          (limit.lift _ (kappaCone r H hx a) ≫ 𝟙 (limit (matchDiag r hx ⋙ H))) ≫ limit.π _ b
        erw [Category.comp_id, Category.assoc, limit.lift_π, limit.lift_π]
        rw [kappaCone_π_app, kappaCone_π_app, ← H.map_comp]
        congr 1
        ext
        change f.hom ≫ a'.hom ≫ b.hom = a.hom ≫ b.hom
        rw [← Category.assoc, f.w] }

/-- The canonical map `κ_x : L_x H → M_x H`. -/
noncomputable def kappa : latching r H hx ⟶ matching r H hx := colimit.desc _ (kappaCocone r H hx)

@[reassoc (attr := simp)]
lemma latchι_kappa_matchπ (a : LatchObj W₂ x) (b : MatchObj W₁ x) :
    latchι r H hx a ≫ kappa r H hx ≫ matchπ r H hx b =
      H.map (ObjectProperty.homMk (a.hom ≫ b.hom)) := by
  unfold latchι kappa matchπ
  erw [colimit.ι_desc_assoc, kappaCocone_ι_app, limit.lift_π]
  rfl

end Kappa

end Lower

section Functoriality

variable {n : ℕ} {x : R} (hx : r.deg x ≤ n)

@[simp]
lemma latchingMap_id (H : (lt r n).FullSubcategory ⥤ C) : latchingMap r (𝟙 H) hx = 𝟙 _ := by
  ext a; simp

@[simp]
lemma matchingMap_id (H : (lt r n).FullSubcategory ⥤ C) : matchingMap r (𝟙 H) hx = 𝟙 _ := by
  ext b; simp

@[reassoc]
lemma latchingMap_comp {H H' H'' : (lt r n).FullSubcategory ⥤ C} (α : H ⟶ H') (β : H' ⟶ H'') :
    latchingMap r (α ≫ β) hx = latchingMap r α hx ≫ latchingMap r β hx := by
  ext a; simp

@[reassoc]
lemma matchingMap_comp {H H' H'' : (lt r n).FullSubcategory ⥤ C} (α : H ⟶ H') (β : H' ⟶ H'') :
    matchingMap r (α ≫ β) hx = matchingMap r α hx ≫ matchingMap r β hx := by
  ext b; simp

/-- Naturality of `κ_x` in the lower diagram. -/
@[reassoc]
lemma kappa_natural {H H' : (lt r n).FullSubcategory ⥤ C} (α : H ⟶ H') :
    kappa r H hx ≫ matchingMap r α hx = latchingMap r α hx ≫ kappa r H' hx := by
  refine latching_hom_ext r H hx fun a => matching_hom_ext r H' hx fun b => ?_
  rw [Category.assoc, Category.assoc, matchingMap_matchπ, latchι_kappa_matchπ_assoc,
    latchι_latchingMap_assoc]
  simp only [Category.assoc, latchι_kappa_matchπ]
  exact α.naturality _

end Functoriality

section Full

variable (F G : R ⥤ C)

/-- The restriction of a full diagram to `R_{<n}`. -/
abbrev restr (n : ℕ) : (lt r n).FullSubcategory ⥤ C := (lt r n).ι ⋙ F

/-- `L_x F` for a full diagram. -/
noncomputable abbrev latchF (x : R) : C := latching r (restr r F (r.deg x)) le_rfl

/-- `M_x F` for a full diagram. -/
noncomputable abbrev matchF (x : R) : C := matching r (restr r F (r.deg x)) le_rfl

/-- The cocone of a full diagram on its latching diagram, at any truncation level `n ≥ deg x`. -/
@[simps]
def latchCoconeAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) : Cocone (latchDiag r hx ⋙ restr r F n) where
  pt := F.obj x
  ι :=
    { app := fun a => F.map a.hom
      naturality := fun a b f => by
        change F.map f.hom ≫ F.map b.hom = F.map a.hom ≫ 𝟙 _
        rw [← F.map_comp, f.w, Category.comp_id] }

/-- The cone of a full diagram on its matching diagram, at any truncation level `n ≥ deg x`. -/
@[simps]
def matchConeAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) : Cone (matchDiag r hx ⋙ restr r F n) where
  pt := F.obj x
  π :=
    { app := fun b => F.map b.hom
      naturality := fun a b f => by
        change 𝟙 _ ≫ F.map b.hom = F.map a.hom ≫ F.map f.hom
        rw [← F.map_comp, f.w, Category.id_comp] }

/-- The latching map `ℓ_x : L_x F → F_x` at truncation level `n`. -/
noncomputable def latchMapAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    latching r (restr r F n) hx ⟶ F.obj x := colimit.desc _ (latchCoconeAt r F hx)

/-- The matching map `m_x : F_x → M_x F` at truncation level `n`. -/
noncomputable def matchMapAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    F.obj x ⟶ matching r (restr r F n) hx := limit.lift _ (matchConeAt r F hx)

/-- The latching map `ℓ_x : L_x F → F_x`. -/
noncomputable abbrev latchMap (x : R) : latchF r F x ⟶ F.obj x := latchMapAt r F le_rfl

/-- The matching map `m_x : F_x → M_x F`. -/
noncomputable abbrev matchMap (x : R) : F.obj x ⟶ matchF r F x := matchMapAt r F le_rfl

@[reassoc (attr := simp)]
lemma latchι_latchMapAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) (a : LatchObj W₂ x) :
    latchι r (restr r F n) hx a ≫ latchMapAt r F hx = F.map a.hom :=
  colimit.ι_desc _ _

@[reassoc (attr := simp)]
lemma matchMapAt_matchπ {n : ℕ} {x : R} (hx : r.deg x ≤ n) (b : MatchObj W₁ x) :
    matchMapAt r F hx ≫ matchπ r (restr r F n) hx b = F.map b.hom :=
  limit.lift_π _ _

lemma latchι_latchMap (x : R) (a : LatchObj W₂ x) :
    latchι r (restr r F (r.deg x)) le_rfl a ≫ latchMap r F x = F.map a.hom :=
  latchι_latchMapAt r F _ a

lemma matchMap_matchπ (x : R) (b : MatchObj W₁ x) :
    matchMap r F x ≫ matchπ r (restr r F (r.deg x)) le_rfl b = F.map b.hom :=
  matchMapAt_matchπ r F _ b

/-- The latching and matching maps of a full diagram compose to `κ_x`. -/
lemma latchMapAt_matchMapAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    latchMapAt r F hx ≫ matchMapAt r F hx = kappa r (restr r F n) hx := by
  refine latching_hom_ext r _ hx fun a => matching_hom_ext r _ hx fun b => ?_
  rw [latchι_latchMapAt_assoc, Category.assoc, Category.assoc, matchMapAt_matchπ, latchι_kappa_matchπ,
    ← F.map_comp]
  rfl

variable {F G} (f : F ⟶ G)

/-- `L_x f : L_x F → L_x G`. -/
noncomputable abbrev latchFMap (x : R) : latchF r F x ⟶ latchF r G x :=
  latchingMap r (Functor.whiskerLeft (lt r (r.deg x)).ι f) le_rfl

/-- `M_x f : M_x F → M_x G`. -/
noncomputable abbrev matchFMap (x : R) : matchF r F x ⟶ matchF r G x :=
  matchingMap r (Functor.whiskerLeft (lt r (r.deg x)).ι f) le_rfl

lemma latchMapAt_comm {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    latchMapAt r F hx ≫ f.app x =
      latchingMap r (Functor.whiskerLeft (lt r n).ι f) hx ≫ latchMapAt r G hx := by
  ext a
  simp only [latchι_latchMapAt_assoc, latchι_latchingMap_assoc, Functor.whiskerLeft_app,
    latchι_latchMapAt]
  exact f.naturality a.hom

lemma matchMapAt_comm {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    f.app x ≫ matchMapAt r G hx =
      matchMapAt r F hx ≫ matchingMap r (Functor.whiskerLeft (lt r n).ι f) hx := by
  ext b
  simp only [Category.assoc, matchMapAt_matchπ, matchingMap_matchπ, matchMapAt_matchπ_assoc,
    Functor.whiskerLeft_app]
  exact (f.naturality b.hom).symm

lemma latchMap_comm (x : R) : latchMap r F x ≫ f.app x = latchFMap r f x ≫ latchMap r G x :=
  latchMapAt_comm r f _

lemma matchMap_comm (x : R) : f.app x ≫ matchMap r G x = matchMap r F x ≫ matchFMap r f x :=
  matchMapAt_comm r f _

section Relative

/-- Small colimits include pushouts. -/
lemma hasPushouts_of_small : HasPushouts C := by
  have := hasColimitsOfSizeShrink.{0, 0, u, u} C
  infer_instance

/-- Small limits include pullbacks. -/
lemma hasPullbacks_of_small : HasPullbacks C := by
  have := hasLimitsOfSizeShrink.{0, 0, u, u} C
  infer_instance

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

/-- The relative latching map `λ_x(f) : F_x ⊔_{L_x F} L_x G → G_x` at truncation level `n`. -/
noncomputable def relLatchAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    pushout (latchMapAt r F hx) (latchingMap r (Functor.whiskerLeft (lt r n).ι f) hx) ⟶ G.obj x :=
  pushout.desc (f.app x) (latchMapAt r G hx) (latchMapAt_comm r f hx)

/-- The relative matching map `μ_x(f) : F_x → G_x ×_{M_x G} M_x F` at truncation level `n`. -/
noncomputable def relMatchAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    F.obj x ⟶ pullback (matchMapAt r G hx) (matchingMap r (Functor.whiskerLeft (lt r n).ι f) hx) :=
  pullback.lift (f.app x) (matchMapAt r F hx) (matchMapAt_comm r f hx)

/-- The relative latching map `λ_x(f) : F_x ⊔_{L_x F} L_x G → G_x`. -/
noncomputable abbrev relLatch (x : R) : pushout (latchMap r F x) (latchFMap r f x) ⟶ G.obj x :=
  relLatchAt r f le_rfl

/-- The relative matching map `μ_x(f) : F_x → G_x ×_{M_x G} M_x F`. -/
noncomputable abbrev relMatch (x : R) : F.obj x ⟶ pullback (matchMap r G x) (matchFMap r f x) :=
  relMatchAt r f le_rfl

@[reassoc (attr := simp)]
lemma inl_relLatchAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    pushout.inl _ _ ≫ relLatchAt r f hx = f.app x := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_relLatchAt {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    pushout.inr _ _ ≫ relLatchAt r f hx = latchMapAt r G hx := pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
lemma relMatchAt_fst {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    relMatchAt r f hx ≫ pullback.fst _ _ = f.app x := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma relMatchAt_snd {n : ℕ} {x : R} (hx : r.deg x ≤ n) :
    relMatchAt r f hx ≫ pullback.snd _ _ = matchMapAt r F hx := pullback.lift_snd _ _ _

lemma inl_relLatch (x : R) : pushout.inl _ _ ≫ relLatch r f x = f.app x := inl_relLatchAt r f _

lemma inr_relLatch (x : R) : pushout.inr _ _ ≫ relLatch r f x = latchMap r G x :=
  inr_relLatchAt r f _

lemma relMatch_fst (x : R) : relMatch r f x ≫ pullback.fst _ _ = f.app x := relMatchAt_fst r f _

lemma relMatch_snd (x : R) : relMatch r f x ≫ pullback.snd _ _ = matchMap r F x :=
  relMatchAt_snd r f _

/-- The relative maps at any level `n` are those at `deg x` (transport along `deg x = n`). -/
lemma hasLiftingProperty_relAt {E B : R ⥤ C} (i : F ⟶ G) (p : E ⟶ B) {n : ℕ} {x : R}
    (hx : r.deg x = n) (h : HasLiftingProperty (relLatch r i x) (relMatch r p x)) :
    HasLiftingProperty (relLatchAt r i hx.le) (relMatchAt r p hx.le) := by
  subst hx; exact h

variable (C)

/-- The Reedy weak equivalences: objectwise weak equivalences. -/
def reedyW [CategoryWithWeakEquivalences C] : MorphismProperty (R ⥤ C) :=
  fun _ _ f => ∀ x, weakEquivalences C (f.app x)

/-- The Reedy cofibrations: every relative latching map is a cofibration. -/
def reedyCof [CategoryWithCofibrations C] : MorphismProperty (R ⥤ C) :=
  fun _ _ f => ∀ x, cofibrations C (relLatch r f x)

/-- The Reedy fibrations: every relative matching map is a fibration. -/
def reedyFib [CategoryWithFibrations C] : MorphismProperty (R ⥤ C) :=
  fun _ _ f => ∀ x, fibrations C (relMatch r f x)

end Relative

end Full

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
