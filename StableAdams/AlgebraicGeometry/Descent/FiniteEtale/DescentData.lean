module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Finite étale schemes and descent data along a morphism

This file builds the objects of finite-surjective effective descent of finite étale schemes; no descent theorem is
asserted here.

* `FiniteEtaleOver S`: the full subcategory of `Over S` on arrows that are finite and étale (actual schemes);
* `pullFE f`: the restriction of the pinned `Over.pullback f` (through `pb`);
* `cmp g f h`: the canonical identification `g^* f^* V ≅ h^* V` when `g ≫ f = h`, with explicit
  pullback-lift components;
* `Datum p`: a descent datum relative to `p : X ⟶ Z`: `V` finite étale over `X` with
  `θ : p₁^* V ≅ p₂^* V` over `R = X ×_Z X`, the diagonal condition `diag` and the triple cocycle `cocycle`
  `θ₁₂ ≫ θ₂₃ = θ₁₃` on `T = R ×_X R`, all after the canonical identifications;
* `Datum.Hom`: maps of `V` over `X` commuting with `θ`;
* `can p U`: the canonical datum of `p^* U`;
* `finiteEtaleToDescent p : FiniteEtaleOver Z ⥤ Datum p`, acting on morphisms by the actual base change.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

/-! ### Pullback of objects over a base -/

/-- Pullback of objects over `Y` along `f`, with the default fibre products; it is definitionally the pinned
`Over.pullback f` (`pb_eq`). -/
@[simps! obj_left obj_hom map_left]
noncomputable def pb {X Y : Scheme.{u}} (f : X ⟶ Y) : Over Y ⥤ Over X where
  obj g := Over.mk (pullback.snd g.hom f)
  map {g k} φ := Over.homMk (pullback.lift (pullback.fst _ _ ≫ φ.left) (pullback.snd _ _)
      (by simp [pullback.condition])) (by simp)
  map_id _ := by ext : 1; dsimp; ext <;> simp
  map_comp _ _ := by ext : 1; dsimp; ext <;> simp

lemma pb_eq {X Y : Scheme.{u}} (f : X ⟶ Y) : pb f = Over.pullback f := rfl

/-! ### Finite étale objects -/

/-- The property of being finite and étale over `S`. -/
def finEt (S : Scheme.{u}) : ObjectProperty (Over S) := fun W => IsFinite W.hom ∧ Etale W.hom

/-- **Finite étale schemes over `S`.** -/
abbrev FiniteEtaleOver (S : Scheme.{u}) := (finEt S).FullSubcategory

instance (S : Scheme.{u}) (W : FiniteEtaleOver S) : IsFinite W.obj.hom := W.property.1
instance (S : Scheme.{u}) (W : FiniteEtaleOver S) : Etale W.obj.hom := W.property.2

lemma finEt_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Over Y) (hW : finEt Y W) :
    finEt X ((pb f).obj W) := by
  have := hW.1; have := hW.2
  exact ⟨inferInstanceAs (IsFinite (pullback.snd W.hom f)), inferInstanceAs (Etale (pullback.snd W.hom f))⟩

/-- **Pullback of finite étale objects**, the restriction of `pb f`. -/
noncomputable def pullFE {X Y : Scheme.{u}} (f : X ⟶ Y) : FiniteEtaleOver Y ⥤ FiniteEtaleOver X :=
  (finEt X).lift ((finEt Y).ι ⋙ pb f) fun W => finEt_pullback f W.obj W.property

/-! ### Canonical identifications of iterated pullbacks -/

section cmp

variable {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y) (h : W ⟶ Y) (hgf : g ≫ f = h)

/-- The canonical isomorphism `g^* f^* V ≅ h^* V` for `g ≫ f = h`. -/
noncomputable def cmp (V : Over Y) :
    (pb g).obj ((pb f).obj V) ≅ (pb h).obj V where
  hom := Over.homMk (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
    simp only [pb_obj_hom, Category.assoc]
    rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc, hgf])) (by simp)
  inv := Over.homMk (pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by
    rw [pullback.condition, Category.assoc, hgf])) (pullback.snd _ _) (by simp)) (by simp)
  hom_inv_id := by
    ext : 1
    dsimp
    ext <;> simp [pullback.condition]
  inv_hom_id := by
    ext : 1
    dsimp
    ext <;> simp

@[reassoc (attr := simp)]
lemma cmp_hom_left_fst (V : Over Y) :
    (cmp g f h hgf V).hom.left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := by
  simp [cmp]

@[reassoc (attr := simp)]
lemma cmp_hom_left_snd (V : Over Y) :
    (cmp g f h hgf V).hom.left ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [cmp]

end cmp

/-! ### Descent data relative to `p` -/

variable {X Z : Scheme.{u}} (p : X ⟶ Z)

/-- `R = X ×_Z X`. -/
noncomputable abbrev R : Scheme.{u} := pullback p p
/-- The first projection `p₁ : R ⟶ X`. -/
noncomputable abbrev p₁ : R p ⟶ X := pullback.fst p p
/-- The second projection `p₂ : R ⟶ X`. -/
noncomputable abbrev p₂ : R p ⟶ X := pullback.snd p p
/-- `T = R ×_X R`, the triple fibre product `X ×_Z X ×_Z X`. -/
noncomputable abbrev T : Scheme.{u} := pullback (p₂ p) (p₁ p)
/-- `q₁₂ : T ⟶ R`. -/
noncomputable abbrev q₁₂ : T p ⟶ R p := pullback.fst _ _
/-- `q₂₃ : T ⟶ R`. -/
noncomputable abbrev q₂₃ : T p ⟶ R p := pullback.snd _ _
/-- `q₁₃ : T ⟶ R`. -/
noncomputable def q₁₃ : T p ⟶ R p :=
  pullback.lift (q₁₂ p ≫ p₁ p) (q₂₃ p ≫ p₂ p) (by
    simp only [Category.assoc]
    rw [pullback.condition, ← Category.assoc, pullback.condition (f := p₂ p), Category.assoc, pullback.condition])

/-- The three projections `T ⟶ X`. -/
noncomputable abbrev r₁ : T p ⟶ X := q₁₂ p ≫ p₁ p
noncomputable abbrev r₂ : T p ⟶ X := q₁₂ p ≫ p₂ p
noncomputable abbrev r₃ : T p ⟶ X := q₂₃ p ≫ p₂ p

lemma q₂₃_p₁ : q₂₃ p ≫ p₁ p = r₂ p := pullback.condition.symm
@[simp] lemma q₁₃_p₁ : q₁₃ p ≫ p₁ p = r₁ p := by simp [q₁₃]
@[simp] lemma q₁₃_p₂ : q₁₃ p ≫ p₂ p = r₃ p := by simp [q₁₃]

/-- The diagonal `X ⟶ R`. -/
noncomputable abbrev Δ : X ⟶ R p := pullback.diagonal p

variable {p}

/-- The pullback of `θ : p₁^* V ⟶ p₂^* V` along `q : T ⟶ R`, transported to `r_a^* V ⟶ r_b^* V`. -/
noncomputable def tr (V : Over X) (θ : (pb (p₁ p)).obj V ⟶ (pb (p₂ p)).obj V)
    {Y : Scheme.{u}} (q : Y ⟶ R p) (a b : Y ⟶ X) (ha : q ≫ p₁ p = a) (hb : q ≫ p₂ p = b) :
    (pb a).obj V ⟶ (pb b).obj V :=
  (cmp q (p₁ p) a ha V).inv ≫ (pb q).map θ ≫ (cmp q (p₂ p) b hb V).hom

variable (p)

/-- **A descent datum for finite étale objects relative to `p`.** -/
structure Datum where
  /-- the finite étale object over `X` -/
  V : FiniteEtaleOver X
  /-- the gluing isomorphism `p₁^* V ≅ p₂^* V` over `R` -/
  θ : (pb (p₁ p)).obj V.obj ≅ (pb (p₂ p)).obj V.obj
  /-- the diagonal condition: `Δ^* θ` is the identity of `(𝟙)^* V` -/
  diag : tr V.obj θ.hom (Δ p) (𝟙 X) (𝟙 X) (by simp) (by simp) = 𝟙 _
  /-- the cocycle condition on `T`: `θ₁₂ ≫ θ₂₃ = θ₁₃` -/
  cocycle : tr V.obj θ.hom (q₁₂ p) (r₁ p) (r₂ p) rfl rfl ≫ tr V.obj θ.hom (q₂₃ p) (r₂ p) (r₃ p) (q₂₃_p₁ p) rfl =
    tr V.obj θ.hom (q₁₃ p) (r₁ p) (r₃ p) (q₁₃_p₁ p) (q₁₃_p₂ p)

namespace Datum

variable {p}

/-- Morphisms of descent data: maps over `X` commuting with `θ`. -/
@[ext]
structure Hom (D D' : Datum p) where
  /-- the map of finite étale objects over `X` -/
  f : D.V ⟶ D'.V
  comm : (pb (p₁ p)).map f.hom ≫ D'.θ.hom = D.θ.hom ≫ (pb (p₂ p)).map f.hom

instance : Category (Datum p) where
  Hom := Hom
  id D := ⟨𝟙 _, by simp⟩
  comp φ ψ := ⟨φ.f ≫ ψ.f, by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc, ψ.comm]
    rw [← Category.assoc, φ.comm, Category.assoc]⟩

@[simp] lemma id_f (D : Datum p) : (𝟙 D : Hom D D).f = 𝟙 _ := rfl
@[simp] lemma comp_f {D D' D'' : Datum p} (φ : D ⟶ D') (ψ : D' ⟶ D'') :
    (φ ≫ ψ : Hom D D'').f = (φ : Hom D D').f ≫ (ψ : Hom D' D'').f := rfl

@[ext] lemma hom_ext {D D' : Datum p} {φ ψ : D ⟶ D'} (h : (φ : Hom D D').f = (ψ : Hom D D').f) : φ = ψ :=
  Hom.ext h

end Datum

/-! ### The canonical datum of a base change -/

/-- The canonical gluing isomorphism of `p^* U`. -/
noncomputable def canIso (U : Over Z) :
    (pb (p₁ p)).obj ((pb p).obj U) ≅ (pb (p₂ p)).obj ((pb p).obj U) :=
  cmp (p₁ p) p (p₁ p ≫ p) rfl U ≪≫ (cmp (p₂ p) p (p₁ p ≫ p) pullback.condition.symm U).symm

lemma can_diag (U : Over Z) :
    tr ((pb p).obj U) (canIso p U).hom (Δ p) (𝟙 X) (𝟙 X) (by simp) (by simp) = 𝟙 _ := by
  ext : 1
  dsimp [tr, canIso, cmp]
  ext <;> simp [pullback.condition]

lemma can_cocycle (U : Over Z) :
    tr ((pb p).obj U) (canIso p U).hom (q₁₂ p) (r₁ p) (r₂ p) rfl rfl ≫
        tr ((pb p).obj U) (canIso p U).hom (q₂₃ p) (r₂ p) (r₃ p) (q₂₃_p₁ p) rfl =
      tr ((pb p).obj U) (canIso p U).hom (q₁₃ p) (r₁ p) (r₃ p) (q₁₃_p₁ p) (q₁₃_p₂ p) := by
  ext : 1
  dsimp [tr, canIso, cmp]
  ext <;> simp [pullback.condition]

/-- **The canonical descent datum of `p^* U`.** -/
noncomputable def can (U : FiniteEtaleOver Z) : Datum p where
  V := (pullFE p).obj U
  θ := canIso p U.obj
  diag := can_diag p U.obj
  cocycle := can_cocycle p U.obj

lemma canIso_naturality {U U' : Over Z} (φ : U ⟶ U') :
    (pb (p₁ p)).map ((pb p).map φ) ≫ (canIso p U').hom = (canIso p U).hom ≫ (pb (p₂ p)).map ((pb p).map φ) := by
  ext : 1
  dsimp [canIso, cmp]
  ext <;> simp [pullback.condition]

/-- **The canonical comparison functor** `U ↦ (p^* U, can)`, acting on morphisms by the actual base change. -/
noncomputable def finiteEtaleToDescent : FiniteEtaleOver Z ⥤ Datum p where
  obj U := can p U
  map {U U'} φ := ⟨(pullFE p).map φ, canIso_naturality p φ.hom⟩
  map_id U := by ext : 1; exact (pullFE p).map_id U
  map_comp φ ψ := by ext : 1; exact (pullFE p).map_comp φ ψ

@[simp] lemma finiteEtaleToDescent_map_f {U U' : FiniteEtaleOver Z} (φ : U ⟶ U') :
    ((finiteEtaleToDescent p).map φ : Datum.Hom _ _).f = (pullFE p).map φ := rfl

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
