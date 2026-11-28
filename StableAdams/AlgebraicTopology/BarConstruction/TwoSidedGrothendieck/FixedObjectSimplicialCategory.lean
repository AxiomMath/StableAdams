module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.SimplicialFamily
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed-object simplicial categories and their two-sided coefficient families

Conventions for `simplicial-two-sided-grothendieck-invariance`
(`fixed-object-simplicial-category-binerve-conventions`):

* `SCat O`: a simplicial category with object set `O`: simplicial sets `Hom a b`, simplicial
  composition and strict (degreewise, simplicially compatible) identities;
* `Lev C k`: its degree-`k` category `C_k` (objects `O`, arrows `(Hom a b)_k`), and the strict
  transition functors `trF C θ : C_k ⥤ C_{k'}`, identity on objects;
* `FCoeff C`, `GCoeff C`: strict simplicial families `F_k : C_kᵒᵖ ⥤ Cat`, `G_k : C_k ⥤ Cat` with
  strict transition transformations `F_k ⟶ trF^op ⋙ F_{k'}` (commuting with the actions) and
  strict simplicial identities;
* `family C F G : Δᵒᵖ ⥤ ReducedSuspensionCWStructure.TwoSided.TSData`, `k ↦ (C_k, F_k, G_k)`;
* `SFun C D`: identity-on-objects simplicial functors; `FMap`, `GMap`: action- and
  transition-compatible coefficient maps; `familyHom`;
* `NF F z`, `NG G z`: the bisimplicial nerves `(k, p) ↦ N_p F_k(z)`, and the induced maps.
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-- **A simplicial category with object set `O`**: simplicial hom sets, simplicial composition and
strict identities. Composition is written in diagrammatic order. -/
structure SCat (O : Type w) where
  /-- the hom simplicial sets -/
  Hom : O → O → SSet.{w}
  /-- the identities, in every degree -/
  id : ∀ (z : O) (k : SimplexCategoryᵒᵖ), (Hom z z).obj k
  /-- degreewise composition -/
  comp : ∀ {a b c : O} {k : SimplexCategoryᵒᵖ}, (Hom a b).obj k → (Hom b c).obj k →
    (Hom a c).obj k
  id_comp : ∀ {a b : O} {k : SimplexCategoryᵒᵖ} (f : (Hom a b).obj k), comp (id a k) f = f
  comp_id : ∀ {a b : O} {k : SimplexCategoryᵒᵖ} (f : (Hom a b).obj k), comp f (id b k) = f
  assoc : ∀ {a b c d : O} {k : SimplexCategoryᵒᵖ} (f : (Hom a b).obj k) (g : (Hom b c).obj k)
    (h : (Hom c d).obj k), comp (comp f g) h = comp f (comp g h)
  map_id : ∀ (z : O) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k'), (Hom z z).map θ (id z k) = id z k'
  map_comp : ∀ {a b c : O} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (f : (Hom a b).obj k)
    (g : (Hom b c).obj k), (Hom a c).map θ (comp f g) = comp ((Hom a b).map θ f) ((Hom b c).map θ g)

variable {O : Type w}

/-- The degree-`k` category `C_k` (a type synonym of `O`). -/
def Lev (_C : SCat O) (_k : SimplexCategoryᵒᵖ) : Type w := O

instance (C : SCat O) (k : SimplexCategoryᵒᵖ) : SmallCategory (Lev C k) where
  Hom a b := (C.Hom a b).obj k
  id a := C.id a k
  comp f g := C.comp f g
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

/-- The strict transition functor `C_k ⥤ C_{k'}`, identity on objects. -/
def trF (C : SCat O) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') : Lev C k ⥤ Lev C k' where
  obj z := z
  map {a b} f := (C.Hom a b).map θ f
  map_id z := C.map_id z θ
  map_comp f g := C.map_comp θ f g

lemma trF_id (C : SCat O) (k : SimplexCategoryᵒᵖ) : trF C (𝟙 k) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun a b f =>
    heq_of_eq (Functor.map_id_apply (C.Hom a b) _ f)

lemma trF_comp (C : SCat O) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'') :
    trF C (θ ≫ θ') = trF C θ ⋙ trF C θ' :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun a b f =>
    heq_of_eq (Functor.map_comp_apply (C.Hom a b) θ θ' f)

/-- **Contravariant coefficients**: `F_k : C_kᵒᵖ ⥤ Cat` with strict transitions commuting with the
actions, satisfying the strict simplicial identities. -/
structure FCoeff (C : SCat O) where
  /-- the coefficient functors -/
  F : ∀ k, (Lev C k)ᵒᵖ ⥤ Cat.{w, w}
  /-- the transitions -/
  φ : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k'), F k ⟶ (trF C θ).op ⋙ F k'
  φ_id : ∀ k, φ (𝟙 k) ≍ 𝟙 (F k)
  φ_comp : ∀ {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k''),
    φ (θ ≫ θ') ≍ φ θ ≫ Functor.whiskerLeft (trF C θ).op (φ θ')

/-- **Covariant coefficients**: `G_k : C_k ⥤ Cat` with strict transitions. -/
structure GCoeff (C : SCat O) where
  /-- the coefficient functors -/
  G : ∀ k, Lev C k ⥤ Cat.{w, w}
  /-- the transitions -/
  ψ : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k'), G k ⟶ trF C θ ⋙ G k'
  ψ_id : ∀ k, ψ (𝟙 k) ≍ 𝟙 (G k)
  ψ_comp : ∀ {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k''),
    ψ (θ ≫ θ') ≍ ψ θ ≫ Functor.whiskerLeft (trF C θ) (ψ θ')

/-- The simplicial family of two-sided data `k ↦ (C_k, F_k, G_k)`. -/
def family (C : SCat O) (F : FCoeff C) (G : GCoeff C) : SimplexCategoryᵒᵖ ⥤ TSData.{w} where
  obj k := { W := Lev C k, F := F.F k, G := G.G k }
  map θ := ⟨trF C θ, F.φ θ, G.ψ θ⟩
  map_id k := TSData.Hom.ext (trF_id C k) (F.φ_id k) (G.ψ_id k)
  map_comp θ θ' := TSData.Hom.ext (trF_comp C θ θ') (F.φ_comp θ θ') (G.ψ_comp θ θ')

/-- **An identity-on-objects simplicial functor** `C → D`. -/
structure SFun (C D : SCat O) where
  /-- the maps of hom simplicial sets -/
  app : ∀ a b : O, C.Hom a b ⟶ D.Hom a b
  map_id : ∀ (z : O) (k : SimplexCategoryᵒᵖ), (app z z).app k (C.id z k) = D.id z k
  map_comp : ∀ {a b c : O} {k : SimplexCategoryᵒᵖ} (f : (C.Hom a b).obj k)
    (g : (C.Hom b c).obj k),
    (app a c).app k (C.comp f g) = D.comp ((app a b).app k f) ((app b c).app k g)

variable {C D : SCat O}

/-- The degree-`k` functor `C_k ⥤ D_k`, identity on objects. -/
def levFun (f : SFun C D) (k : SimplexCategoryᵒᵖ) : Lev C k ⥤ Lev D k where
  obj z := z
  map {a b} g := (f.app a b).app k g
  map_id z := f.map_id z k
  map_comp g g' := f.map_comp g g'

lemma levFun_tr (f : SFun C D) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    trF C θ ⋙ levFun f k' = levFun f k ⋙ trF D θ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun a b g =>
    heq_of_eq (ConcreteCategory.congr_hom ((f.app a b).naturality θ) g)

/-- **Coefficient maps** `F_k(z) → F'_k(z)`, compatible with the actions (naturality) and with the
transitions. -/
structure FMap (f : SFun C D) (F : FCoeff C) (F' : FCoeff D) where
  /-- the maps -/
  m : ∀ k, F.F k ⟶ (levFun f k).op ⋙ F'.F k
  nat : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k'),
    F.φ θ ≫ Functor.whiskerLeft (trF C θ).op (m k') ≍
      m k ≫ Functor.whiskerLeft (levFun f k).op (F'.φ θ)

/-- Covariant coefficient maps. -/
structure GMap (f : SFun C D) (G : GCoeff C) (G' : GCoeff D) where
  /-- the maps -/
  m : ∀ k, G.G k ⟶ levFun f k ⋙ G'.G k
  nat : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k'),
    G.ψ θ ≫ Functor.whiskerLeft (trF C θ) (m k') ≍ m k ≫ Functor.whiskerLeft (levFun f k) (G'.ψ θ)

variable {F : FCoeff C} {G : GCoeff C} {F' : FCoeff D} {G' : GCoeff D}

/-- The induced map of families of two-sided data. -/
def familyHom (f : SFun C D) (mF : FMap f F F') (mG : GMap f G G') :
    family C F G ⟶ family D F' G' where
  app k := ⟨levFun f k, mF.m k, mG.m k⟩
  naturality _ _ θ := TSData.Hom.ext (levFun_tr f θ) (mF.nat θ) (mG.nat θ)

/-! ### Bisimplicial nerves of the coefficients -/

lemma app_heq {J K : Type*} [Category J] [Category K] {P Q Q' : J ⥤ K} (h : Q = Q')
    {α : P ⟶ Q} {β : P ⟶ Q'} (hαβ : α ≍ β) (x : J) : α.app x ≍ β.app x := by
  subst h
  rw [eq_of_heq hαβ]

lemma F_comp_obj_eq (F : FCoeff C) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'') :
    (trF C (θ ≫ θ')).op ⋙ F.F k'' = (trF C θ).op ⋙ (trF C θ').op ⋙ F.F k'' := by
  rw [trF_comp]; rfl

/-- `(k, p) ↦ N_p F_k(z)`. -/
def NF (F : FCoeff C) (z : O) : BisSet.{w} where
  obj k := nerve ((F.F k).obj (op z))
  map θ := nerveMap ((F.φ θ).app (op z)).toFunctor
  map_id k := by
    have h : (F.φ (𝟙 k)).app (op z) = 𝟙 _ :=
      eq_of_heq (app_heq (by rw [trF_id]; rfl) (F.φ_id k) (op z))
    rw [h]
    rfl
  map_comp θ θ' := by
    have h : (F.φ (θ ≫ θ')).app (op z) = (F.φ θ).app (op z) ≫ (F.φ θ').app (op z) :=
      eq_of_heq (app_heq (F_comp_obj_eq F θ θ') (F.φ_comp θ θ') (op z))
    rw [h]
    rfl

lemma G_comp_obj_eq (G : GCoeff C) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'') :
    trF C (θ ≫ θ') ⋙ G.G k'' = trF C θ ⋙ trF C θ' ⋙ G.G k'' := by
  rw [trF_comp]; rfl

/-- `(k, p) ↦ N_p G_k(z)`. -/
def NG (G : GCoeff C) (z : O) : BisSet.{w} where
  obj k := nerve ((G.G k).obj z)
  map θ := nerveMap ((G.ψ θ).app z).toFunctor
  map_id k := by
    have h : (G.ψ (𝟙 k)).app z = 𝟙 _ := eq_of_heq (app_heq (by rw [trF_id]; rfl) (G.ψ_id k) z)
    rw [h]
    rfl
  map_comp θ θ' := by
    have h : (G.ψ (θ ≫ θ')).app z = (G.ψ θ).app z ≫ (G.ψ θ').app z :=
      eq_of_heq (app_heq (G_comp_obj_eq G θ θ') (G.ψ_comp θ θ') z)
    rw [h]
    rfl

lemma FMap_comp_obj_eq (f : SFun C D) (F' : FCoeff D) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    (trF C θ).op ⋙ (levFun f k').op ⋙ F'.F k' = (levFun f k).op ⋙ (trF D θ).op ⋙ F'.F k' := by
  change (trF C θ ⋙ levFun f k').op ⋙ F'.F k' = (levFun f k ⋙ trF D θ).op ⋙ F'.F k'
  rw [levFun_tr]

/-- The induced map `N F(z) → N F'(z)` of bisimplicial nerves. -/
def NFmap {f : SFun C D} (mF : FMap f F F') (z : O) : NF F z ⟶ NF F' z where
  app k := nerveMap ((mF.m k).app (op z)).toFunctor
  naturality k k' θ := by
    have h : (F.φ θ).app (op z) ≫ (mF.m k').app (op z) =
        (mF.m k).app (op z) ≫ (F'.φ θ).app (op z) :=
      eq_of_heq (app_heq (FMap_comp_obj_eq f F' θ) (mF.nat θ) (op z))
    change nerveMap _ ≫ nerveMap _ = nerveMap _ ≫ nerveMap _
    exact congrArg (fun T => nerveMap (Cat.Hom.toFunctor T)) h

lemma GMap_comp_obj_eq (f : SFun C D) (G' : GCoeff D) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    trF C θ ⋙ levFun f k' ⋙ G'.G k' = levFun f k ⋙ trF D θ ⋙ G'.G k' := by
  rw [← Functor.assoc, levFun_tr]; rfl

/-- The induced map `N G(z) → N G'(z)`. -/
def NGmap {f : SFun C D} (mG : GMap f G G') (z : O) : NG G z ⟶ NG G' z where
  app k := nerveMap ((mG.m k).app z).toFunctor
  naturality k k' θ := by
    have h : (G.ψ θ).app z ≫ (mG.m k').app z = (mG.m k).app z ≫ (G'.ψ θ).app z :=
      eq_of_heq (app_heq (GMap_comp_obj_eq f G' θ) (mG.nat θ) z)
    change nerveMap _ ≫ nerveMap _ = nerveMap _ ≫ nerveMap _
    exact congrArg (fun T => nerveMap (Cat.Hom.toFunctor T)) h

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
