module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unbased algebraic Γ-diagram on an arbitrary full subcategory of simplicial schemes

Let `P` be a graded permutative category of right actions internal to schemes over `B` and `C` an
**arbitrary full subcategory** (`ObjectProperty`) of simplicial schemes over `B`, with explicit
membership witnesses for the constant terminal simplicial scheme (`hT`) and for every full diagonal
action nerve `D_I = Δ ∘ N 𝒜_I` (`hD`). Let `E0 : C ⥤ SSet.{v}` be an unbased functor on all scheme
maps between objects of `C`, in any universe `v`.

* **Unbased diagram** `preGamma P C hD E0 : FinPt ⥤ SSet.{v}`, `𝐧 ↦ ∐_{I ∈ ℕⁿ} E0(D_I)`, on all based maps
  through the actual May maps (the constant permutation labels are kept; no pointing is used).
* **Grading fibers**: `preFiber`, with `fiberIso`: every grading fiber is `E0(D_I)`, and
  `fiberIso_act`: the action of a based map on the fibers is `E0` of the May map `pieceC`.
* **Terminal object**: `termC`, the constant terminal simplicial scheme as an object of `C`, and
  `zeroIsoC`: in grading zero the full diagonal nerve is that terminal object.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory Opposite

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B))

/-! ### The domain -/

section domain

variable {C}

lemma fs_eqToHom_hom {X Y : C.FullSubcategory} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  subst h; rfl

end domain

variable (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J))

/-- The full diagonal action nerve `D_J` as an object of `C`. -/
noncomputable def fullC {n : ℕ} (J : Fin n → ℕ) : C.FullSubcategory := ⟨diagN P J, hD J⟩

/-- The actual May map on the `a`-summand, in `C`. -/
noncomputable def pieceC {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    fullC P C hD (vecI a) ⟶ fullC P C hD (vecI (MonoidGamma.push f a)) :=
  ObjectProperty.homMk (gammaPiece P f a)

lemma pieceC_id (X : FinPt) (a : MonoidGamma.Vec ℕ X) :
    pieceC P C hD (𝟙 X) a ≫ eqToHom (congrArg (fun a => fullC P C hD (vecI a)) (MonoidGamma.push_id a)) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, fs_eqToHom_hom]
  exact piece_id P X a

lemma pieceC_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (a : MonoidGamma.Vec ℕ X) :
    pieceC P C hD (f ≫ g) a ≫ eqToHom (congrArg (fun a => fullC P C hD (vecI a)) (MonoidGamma.push_comp f g a)) =
      pieceC P C hD f a ≫ pieceC P C hD g (MonoidGamma.push f a) := by
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, fs_eqToHom_hom]
  exact piece_comp P f g a

/-! ### The unbased diagram -/

variable (E0 : C.FullSubcategory ⥤ SSet.{v})

/-- The summands `∐_{I} E0(D_I)` in simplicial degree `k`. -/
abbrev Summ (X : FinPt) (k : SimplexCategoryᵒᵖ) : Type v :=
  Σ a : MonoidGamma.Vec ℕ X, (E0.obj (fullC P C hD (vecI a))).obj k

lemma sigma_ext_C {V : Type} (Fam : V → C.FullSubcategory) {k : SimplexCategoryᵒᵖ} {a b : V}
    (h : a = b) (x : (E0.obj (Fam a)).obj k) (y : (E0.obj (Fam b)).obj k)
    (hxy : (E0.map (eqToHom (congrArg Fam h))).app k x = y) :
    (⟨a, x⟩ : Σ v, (E0.obj (Fam v)).obj k) = ⟨b, y⟩ := by
  subst h
  rw [eqToHom_refl, E0.map_id] at hxy
  subst hxy
  rfl

/-- The simplicial operators on the summands. -/
noncomputable def levelMap (X : FinPt) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    Summ P C hD E0 X k → Summ P C hD E0 X k' :=
  fun | ⟨a, x⟩ => ⟨a, (E0.obj (fullC P C hD (vecI a))).map θ x⟩

lemma levelMap_mk (X : FinPt) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (a : MonoidGamma.Vec ℕ X)
    (x : (E0.obj (fullC P C hD (vecI a))).obj k) :
    levelMap P C hD E0 X θ ⟨a, x⟩ = ⟨a, (E0.obj (fullC P C hD (vecI a))).map θ x⟩ := rfl

/-- The simplicial set `∐_{I ∈ ℕⁿ} E0(D_I)`. -/
noncomputable def preObj (X : FinPt) : SSet.{v} where
  obj k := Summ P C hD E0 X k
  map θ := TypeCat.ofHom (levelMap P C hD E0 X θ)
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨a, x⟩ := p
    show levelMap P C hD E0 X (𝟙 k) ⟨a, x⟩ = ⟨a, x⟩
    rw [levelMap_mk, Functor.map_id_apply]
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨a, x⟩ := p
    show levelMap P C hD E0 X (θ ≫ θ') ⟨a, x⟩ = levelMap P C hD E0 X θ' (levelMap P C hD E0 X θ ⟨a, x⟩)
    rw [levelMap_mk, levelMap_mk, levelMap_mk, Functor.map_comp_apply]

/-- The action of a based map: `E0` of the actual May map, summandwise. -/
noncomputable def mapFun {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) :
    Summ P C hD E0 X k → Summ P C hD E0 Y k :=
  fun | ⟨a, x⟩ => ⟨MonoidGamma.push f a, (E0.map (pieceC P C hD f a)).app k x⟩

lemma mapFun_mk {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) (a : MonoidGamma.Vec ℕ X)
    (x : (E0.obj (fullC P C hD (vecI a))).obj k) :
    mapFun P C hD E0 f k ⟨a, x⟩ = ⟨MonoidGamma.push f a, (E0.map (pieceC P C hD f a)).app k x⟩ := rfl

lemma mapFun_natural {X Y : FinPt} (f : X ⟶ Y) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (p : Summ P C hD E0 X k) :
    levelMap P C hD E0 Y θ (mapFun P C hD E0 f k p) = mapFun P C hD E0 f k' (levelMap P C hD E0 X θ p) := by
  obtain ⟨a, x⟩ := p
  rw [mapFun_mk, levelMap_mk, levelMap_mk, mapFun_mk,
    ← NatTrans.naturality_apply (E0.map (pieceC P C hD f a)) θ x]

lemma mapFun_id (X : FinPt) (k : SimplexCategoryᵒᵖ) (p : Summ P C hD E0 X k) :
    mapFun P C hD E0 (𝟙 X) k p = p := by
  obtain ⟨a, x⟩ := p
  rw [mapFun_mk]
  refine sigma_ext_C C E0 (fun a => fullC P C hD (vecI a)) (MonoidGamma.push_id a) _ _ ?_
  rw [← NatTrans.comp_app_apply, ← E0.map_comp, pieceC_id, E0.map_id]
  rfl

lemma mapFun_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (k : SimplexCategoryᵒᵖ) (p : Summ P C hD E0 X k) :
    mapFun P C hD E0 (f ≫ g) k p = mapFun P C hD E0 g k (mapFun P C hD E0 f k p) := by
  obtain ⟨a, x⟩ := p
  rw [mapFun_mk, mapFun_mk, mapFun_mk]
  refine sigma_ext_C C E0 (fun a => fullC P C hD (vecI a)) (MonoidGamma.push_comp f g a) _ _ ?_
  rw [← NatTrans.comp_app_apply, ← E0.map_comp, pieceC_comp, E0.map_comp, NatTrans.comp_app_apply]

/-- **The unbased Γ-diagram** `𝐧 ↦ ∐_{I ∈ ℕⁿ} E0(D_I)` on all based maps, through the actual May maps. -/
noncomputable def preGamma : FinPt ⥤ SSet.{v} where
  obj X := preObj P C hD E0 X
  map {X Y} f :=
    { app := fun k => TypeCat.ofHom (mapFun P C hD E0 f k)
      naturality := fun k k' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        exact (mapFun_natural P C hD E0 f θ p).symm }
  map_id X := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => mapFun_id P C hD E0 X k p)
  map_comp f g := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    mapFun_comp P C hD E0 f g k p)

lemma preGamma_map_app {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) (p : Summ P C hD E0 X k) :
    ((preGamma P C hD E0).map f).app k p = mapFun P C hD E0 f k p := rfl

/-- **The additive rank grading**: every structure map sends the `I`-summand to the `f_* I`-summand. -/
lemma mapFun_fst {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) (p : Summ P C hD E0 X k) :
    (mapFun P C hD E0 f k p).1 = MonoidGamma.push f p.1 := by
  obtain ⟨a, x⟩ := p; rfl

/-! ### Grading fibers of the unbased diagram -/

/-- The grading fiber `{x ∈ ∐_J E0(D_J)(𝐧) | grade x = I}`. -/
noncomputable def preFiber (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) : SSet.{v} where
  obj k := {p : Summ P C hD E0 (FinPt.of n) k // p.1 = I}
  map θ := TypeCat.ofHom fun p => ⟨levelMap P C hD E0 _ θ p.1, by obtain ⟨⟨a, x⟩, h⟩ := p; exact h⟩
  map_id k := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    obtain ⟨⟨a, x⟩, h⟩ := p
    show levelMap P C hD E0 _ (𝟙 k) ⟨a, x⟩ = ⟨a, x⟩
    rw [levelMap_mk, Functor.map_id_apply])
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    obtain ⟨⟨a, x⟩, h⟩ := p
    show levelMap P C hD E0 _ (θ ≫ θ') ⟨a, x⟩ = levelMap P C hD E0 _ θ' (levelMap P C hD E0 _ θ ⟨a, x⟩)
    rw [levelMap_mk, levelMap_mk, levelMap_mk, Functor.map_comp_apply])

/-- The inverse of the summand inclusion: transport along the grade equation. -/
noncomputable def fiberInvFun (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (k : SimplexCategoryᵒᵖ) :
    {p : Summ P C hD E0 (FinPt.of n) k // p.1 = I} → (E0.obj (fullC P C hD (vecI I))).obj k :=
  fun | ⟨⟨a, x⟩, h⟩ => (E0.map (eqToHom (congrArg (fun a => fullC P C hD (vecI a)) h))).app k x

lemma fiberInvFun_mk (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (k : SimplexCategoryᵒᵖ) (a : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n)
    (x : (E0.obj (fullC P C hD (vecI a))).obj k) (h : a = I) :
    fiberInvFun P C hD E0 n I k ⟨⟨a, x⟩, h⟩ =
      (E0.map (eqToHom (congrArg (fun a => fullC P C hD (vecI a)) h))).app k x := rfl

/-- **The grading fiber is `E0(D_I)`**: an actual isomorphism of simplicial sets. -/
noncomputable def fiberIso (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) :
    E0.obj (fullC P C hD (vecI I)) ≅ preFiber P C hD E0 n I where
  hom :=
    { app := fun k => TypeCat.ofHom fun x => ⟨⟨I, x⟩, rfl⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun k => TypeCat.ofHom (fiberInvFun P C hD E0 n I k)
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨⟨a, x⟩, h⟩ := p
        subst h
        show fiberInvFun P C hD E0 n a k' ⟨⟨a, (E0.obj (fullC P C hD (vecI a))).map θ x⟩, rfl⟩ = _
        rw [fiberInvFun_mk]
        show _ = (E0.obj (fullC P C hD (vecI a))).map θ (fiberInvFun P C hD E0 n a k ⟨⟨a, x⟩, rfl⟩)
        rw [fiberInvFun_mk, eqToHom_refl, E0.map_id]
        rfl }
  hom_inv_id := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    show fiberInvFun P C hD E0 n I k ⟨⟨I, x⟩, rfl⟩ = x
    rw [fiberInvFun_mk, eqToHom_refl, E0.map_id]
    rfl)
  inv_hom_id := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨⟨a, x⟩, h⟩ := p
    subst h
    show (⟨⟨a, fiberInvFun P C hD E0 n a k ⟨⟨a, x⟩, rfl⟩⟩, rfl⟩ : {p : Summ P C hD E0 (FinPt.of n) k // p.1 = a}) =
      ⟨⟨a, x⟩, rfl⟩
    rw [fiberInvFun_mk, eqToHom_refl, E0.map_id]
    rfl)

lemma fiberIso_hom_app (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (k : SimplexCategoryᵒᵖ)
    (x : (E0.obj (fullC P C hD (vecI I))).obj k) :
    ((fiberIso P C hD E0 n I).hom.app k x).1 = ⟨I, x⟩ := rfl

/-- The action `d : E_I(𝐦) ⟶ E_{d I}(𝐧)` on unbased fibers. -/
noncomputable def preFiberAct {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m) :
    preFiber P C hD E0 m I ⟶ preFiber P C hD E0 n (MonoidGamma.push d I) where
  app k := TypeCat.ofHom fun p => ⟨mapFun P C hD E0 d k p.1, by rw [mapFun_fst, p.2]⟩
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (mapFun_natural P C hD E0 d θ p.1).symm

/-- The action on fibers is `E0` of the May map, under `fiberIso`. -/
lemma fiberIso_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m) :
    (fiberIso P C hD E0 m I).hom ≫ preFiberAct P C hD E0 d I =
      E0.map (pieceC P C hD d I) ≫ (fiberIso P C hD E0 n (MonoidGamma.push d I)).hom :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-! ### The terminal object -/

section pointed

variable (hT : C ptSimp)

/-- The constant terminal simplicial scheme as an object of `C`. -/
noncomputable def termC : C.FullSubcategory := ⟨ptSimp, hT⟩

/-- In grading zero the full diagonal nerve is the terminal object, in `C`. -/
noncomputable def zeroIsoC (n : ℕ) : fullC P C hD (fun _ : Fin n => 0) ≅ termC C hT :=
  ObjectProperty.isoMk _ (diagNZeroIso P n)

variable {E0} (hE : ∀ k, Unique ((E0.obj (termC C hT)).obj k))

end pointed

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
