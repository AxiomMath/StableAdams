module

public import StableAdams.CategoryTheory.Monad.CosimplicialResolution
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonad
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The simplicial totalization and the affine completion

For a cosimplicial simplicial set `Z`, an `r`-simplex of `Tot Z` is a family of maps
`z_n : Δ[r] ⊗ Δ[n] ⟶ Z^n` with `z_n ≫ Z(α) = (Δ[r] ◁ Δ[α]) ≫ z_m` for `α : [n] ⟶ [m]`, i.e. a
map of cosimplicial simplicial sets `cyl r ⟶ Z`, where `cyl r = Δ[r] ⊗ Δ[•]`. Products are the
chosen cartesian products of `SSet` (degreewise products of types, `(f ⊗ₘ g)(x, y) = (f x, g y)`),
and of cosimplicial objects objectwise.

The completion is `X^_p = Tot (C_{A_R}^• X)` for `R = 𝔽_p`, here `ULift.{u} (ZMod p)` so that the
affine monad acts on `SSet.{u}`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Totalization

open SSet

/-- `cyl r = Δ[r] ⊗ Δ[•]`, functorial in `r` through the first factor. -/
def cyl : SimplexCategory ⥤ CosimplicialObject SSet.{u} where
  obj r := SSet.stdSimplex ⋙ tensorLeft (SSet.stdSimplex.obj r)
  map f :=
    { app n := SSet.stdSimplex.map f ▷ SSet.stdSimplex.obj n
      naturality _ _ α := whisker_exchange (SSet.stdSimplex.map f) (SSet.stdSimplex.map α) }
  map_id r := NatTrans.ext <| funext fun n => by
    change SSet.stdSimplex.map (𝟙 r) ▷ SSet.stdSimplex.obj n = 𝟙 _
    rw [CategoryTheory.Functor.map_id, id_whiskerRight]
  map_comp f g := NatTrans.ext <| funext fun n => by
    change SSet.stdSimplex.map (f ≫ g) ▷ SSet.stdSimplex.obj n =
      SSet.stdSimplex.map f ▷ SSet.stdSimplex.obj n ≫ SSet.stdSimplex.map g ▷ SSet.stdSimplex.obj n
    rw [CategoryTheory.Functor.map_comp, comp_whiskerRight]

@[simp]
lemma cyl_obj_obj (r n : SimplexCategory) :
    ((cyl.{u}.obj r).obj n) = SSet.stdSimplex.obj r ⊗ SSet.stdSimplex.obj n := rfl

@[simp]
lemma cyl_obj_map (r : SimplexCategory) {n m : SimplexCategory} (α : n ⟶ m) :
    (cyl.{u}.obj r).map α = SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map α := rfl

@[simp]
lemma cyl_map_app {r r' : SimplexCategory} (f : r ⟶ r') (n : SimplexCategory) :
    (cyl.{u}.map f).app n = SSet.stdSimplex.map f ▷ SSet.stdSimplex.obj n := rfl

/-- The totalization of one cosimplicial simplicial set: `Tot(Z)_r = (cyl r ⟶ Z)`, simplicial
operators acting by precomposition on the first factor. -/
def totObj (Z : CosimplicialObject SSet.{u}) : SSet.{u} where
  obj r := cyl.obj r.unop ⟶ Z
  map f := TypeCat.ofHom fun z => cyl.map f.unop ≫ z
  map_id r := TypeCat.homEquiv.injective <| funext fun z =>
    (congrArg (· ≫ z) (cyl.map_id r.unop)).trans (Category.id_comp z)
  map_comp f g := TypeCat.homEquiv.injective <| funext fun z =>
    (congrArg (· ≫ z) (cyl.map_comp g.unop f.unop)).trans (Category.assoc _ _ _)

/-- `simplicial-totalization-model`: the totalization functor, maps of cosimplicial objects
acting by postcomposition. -/
def Tot : CosimplicialObject SSet.{u} ⥤ SSet.{u} where
  obj := totObj
  map g :=
    { app _ := TypeCat.ofHom fun z => z ≫ g
      naturality _ _ _ := by ext z; exact Category.assoc _ _ _ }
  map_id Z := by ext r z; exact Category.comp_id z
  map_comp f g := by ext r z; exact (Category.assoc z f g).symm

@[simp]
lemma Tot_obj_obj (Z : CosimplicialObject SSet.{u}) (r : SimplexCategoryᵒᵖ) :
    (Tot.obj Z).obj r = (cyl.obj r.unop ⟶ Z) := rfl

lemma Tot_obj_map_app (Z : CosimplicialObject SSet.{u}) {r r' : SimplexCategoryᵒᵖ} (f : r ⟶ r')
    (z : (Tot.obj Z).obj r) (n : SimplexCategory) :
    (((Tot.obj Z).map f z : cyl.obj r'.unop ⟶ Z)).app n =
      SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj n ≫ (z : cyl.obj r.unop ⟶ Z).app n := rfl

lemma Tot_map_app_app {Z W : CosimplicialObject SSet.{u}} (g : Z ⟶ W) (r : SimplexCategoryᵒᵖ)
    (z : (Tot.obj Z).obj r) (n : SimplexCategory) :
    (((Tot.map g).app r z : cyl.obj r.unop ⟶ W)).app n =
      (z : cyl.obj r.unop ⟶ Z).app n ≫ g.app n := rfl

/-! ### Products -/

/-- `Tot(Z ⊗ W) ≅ Tot(Z) ⊗ Tot(W)`: a family into `Z^n ⊗ W^n` is a pair of families. -/
def totProdIso (Z W : CosimplicialObject SSet.{u}) : Tot.obj (Z ⊗ W) ≅ Tot.obj Z ⊗ Tot.obj W :=
  NatIso.ofComponents
    (fun r => Equiv.toIso
      { toFun z := ((z : cyl.obj r.unop ⟶ Z ⊗ W) ≫ fst Z W,
          (z : cyl.obj r.unop ⟶ Z ⊗ W) ≫ snd Z W)
        invFun z := (lift z.1 z.2 : cyl.obj r.unop ⟶ Z ⊗ W)
        left_inv z := (lift_fst_snd_comp (z : cyl.obj r.unop ⟶ Z ⊗ W))
        right_inv z := Prod.ext (lift_fst _ _) (lift_snd _ _) })
    (fun f => by
      ext z
      exact Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))
where
  lift_fst_snd_comp {T : CosimplicialObject SSet.{u}} (z : T ⟶ Z ⊗ W) :
      lift (z ≫ fst Z W) (z ≫ snd Z W) = z := by
    ext1 <;> simp

lemma totProdIso_hom_app (Z W : CosimplicialObject SSet.{u}) (r : SimplexCategoryᵒᵖ)
    (z : (Tot.obj (Z ⊗ W)).obj r) :
    (totProdIso Z W).hom.app r z =
      ((z : cyl.obj r.unop ⟶ Z ⊗ W) ≫ fst Z W, (z : cyl.obj r.unop ⟶ Z ⊗ W) ≫ snd Z W) := rfl

lemma totProdIso_inv_app (Z W : CosimplicialObject SSet.{u}) (r : SimplexCategoryᵒᵖ)
    (z : (Tot.obj Z ⊗ Tot.obj W).obj r) :
    (totProdIso Z W).inv.app r z =
      (lift (z.1 : cyl.obj r.unop ⟶ Z) (z.2 : cyl.obj r.unop ⟶ W) : cyl.obj r.unop ⟶ Z ⊗ W) :=
  rfl

/-- The product isomorphism is the comparison map `lift (Tot fst) (Tot snd)`. -/
theorem totProdIso_hom (Z W : CosimplicialObject SSet.{u}) :
    (totProdIso Z W).hom = lift (Tot.map (fst Z W)) (Tot.map (snd Z W)) := rfl

/-- Naturality of `totProdIso` in both variables. -/
theorem totProdIso_hom_naturality {Z Z' W W' : CosimplicialObject SSet.{u}} (f : Z ⟶ Z')
    (g : W ⟶ W') :
    Tot.map (f ⊗ₘ g) ≫ (totProdIso Z' W').hom = (totProdIso Z W).hom ≫ (Tot.map f ⊗ₘ Tot.map g) := by
  rw [totProdIso_hom, totProdIso_hom]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [← CategoryTheory.Functor.map_comp]

theorem totProdIso_inv_naturality {Z Z' W W' : CosimplicialObject SSet.{u}} (f : Z ⟶ Z')
    (g : W ⟶ W') :
    (Tot.map f ⊗ₘ Tot.map g) ≫ (totProdIso Z' W').inv = (totProdIso Z W).inv ≫ Tot.map (f ⊗ₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, totProdIso_hom_naturality, Iso.inv_hom_id_assoc]

/-! ### The terminal cosimplicial object -/

/-- The constant singleton cosimplicial object has exactly one compatible family in every degree. -/
instance (r : SimplexCategoryᵒᵖ) : Unique ((Tot.obj (𝟙_ (CosimplicialObject SSet.{u}))).obj r) where
  default := (toUnit _ : cyl.obj r.unop ⟶ 𝟙_ _)
  uniq z := toUnit_unique (z : cyl.obj r.unop ⟶ 𝟙_ _) _

/-! ### Maps into a totalization from a coaugmentation -/

/-- A map `ε : const X ⟶ Z` gives `X ⟶ Tot Z`: an `r`-simplex `x : Δ[r] ⟶ X` goes to the family
`Δ[r] ⊗ Δ[n] ⟶ Δ[r] ⟶ X ⟶ Z^n`. -/
def totLift {X : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (ε : (CosimplicialObject.const SSet.{u}).obj X ⟶ Z) : X ⟶ Tot.obj Z where
  app r := TypeCat.ofHom fun x =>
    ({ app n := fst _ _ ≫ yonedaEquiv.symm x ≫ ε.app n
       naturality n m α := by
         have h : ε.app m = ε.app n ≫ Z.map α := by simpa using ε.naturality α
         change SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map α ≫ fst _ _ ≫ yonedaEquiv.symm x ≫ ε.app m =
           (fst _ _ ≫ yonedaEquiv.symm x ≫ ε.app n) ≫ Z.map α
         rw [whiskerLeft_fst_assoc, h]; simp only [Category.assoc] } : cyl.obj r.unop ⟶ Z)
  naturality r r' f := by
    refine TypeCat.homEquiv.injective (funext fun x => NatTrans.ext (funext fun n => ?_))
    change fst _ _ ≫ yonedaEquiv.symm (X.map f x) ≫ ε.app n =
      SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj n ≫ fst _ _ ≫ yonedaEquiv.symm x ≫ ε.app n
    rw [whiskerRight_fst_assoc, yonedaEquiv_symm_naturality_left_assoc]
    rfl

lemma totLift_app_app {X : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (ε : (CosimplicialObject.const SSet.{u}).obj X ⟶ Z) (r : SimplexCategoryᵒᵖ) (x : X.obj r)
    (n : SimplexCategory) :
    (((totLift ε).app r x : cyl.obj r.unop ⟶ Z)).app n =
      fst _ _ ≫ yonedaEquiv.symm x ≫ ε.app n := rfl

lemma totLift_comp {X : SSet.{u}} {Z Z' : CosimplicialObject SSet.{u}}
    (ε : (CosimplicialObject.const SSet.{u}).obj X ⟶ Z) (g : Z ⟶ Z') :
    totLift ε ≫ Tot.map g = totLift (ε ≫ g) := by
  ext r x : 4
  apply NatTrans.ext
  funext n
  rfl

lemma comp_totLift {X Y : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (φ : X ⟶ Y)
    (ε : (CosimplicialObject.const SSet.{u}).obj Y ⟶ Z) :
    φ ≫ totLift ε = totLift ((CosimplicialObject.const SSet.{u}).map φ ≫ ε) := by
  ext r x : 4
  apply NatTrans.ext
  funext n
  change fst _ _ ≫ yonedaEquiv.symm (φ.app r x) ≫ ε.app n =
    fst _ _ ≫ yonedaEquiv.symm x ≫ φ ≫ ε.app n
  rw [← yonedaEquiv_symm_comp, Category.assoc]

/-! ### The affine completion -/

open StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

/-- `𝔽_p` in universe `u`, so that the affine monad acts on `SSet.{u}`. -/
abbrev Fp (p : ℕ) : Type u := ULift.{u} (ZMod p)

/-- The affine resolution monad `A_{𝔽_p}` acting degreewise on `SSet.{u}`. -/
abbrev Ap (p : ℕ) : Monad SSet.{u} := simplicialMonad (Fp.{u} p)

variable (p : ℕ)

/-- `bk-affine-totalization-model`: `X^_p = Tot (C_{A_{𝔽_p}}^• X)`. -/
def completion [Fact p.Prime] (X : SSet.{u}) : SSet.{u} := Tot.obj (resolution (Ap.{u} p) X)

/-- The completion as a functor. -/
def completionFunctor [Fact p.Prime] : SSet.{u} ⥤ SSet.{u} := resolutionFunctor (Ap.{u} p) ⋙ Tot

lemma completionFunctor_obj [Fact p.Prime] (X : SSet.{u}) : (completionFunctor p).obj X = completion p X := rfl

/-- The unit `X ⟶ X^_p`, induced by the coaugmentation of the resolution. -/
def completionUnit [Fact p.Prime] (X : SSet.{u}) : X ⟶ completion p X :=
  totLift (augmentedResolution (Ap.{u} p) X).hom

/-- The unit formula: an `r`-simplex `x` goes to the family
`Δ[r] ⊗ Δ[n] ⟶ Δ[r] ⟶ X ⟶ A^{n+1} X` (projection, `x`, coaugmentation). -/
theorem completionUnit_app [Fact p.Prime] (X : SSet.{u}) (r : SimplexCategoryᵒᵖ) (x : X.obj r)
    (n : SimplexCategory) :
    (((completionUnit p X).app r x : cyl.obj r.unop ⟶ resolution (Ap.{u} p) X)).app n =
      fst (SSet.stdSimplex.obj r.unop) (SSet.stdSimplex.obj n) ≫ yonedaEquiv.symm x ≫
        coaug (Ap.{u} p) X n := rfl

/-- Naturality of the unit. -/
theorem completionUnit_naturality [Fact p.Prime] {X Y : SSet.{u}} (φ : X ⟶ Y) :
    φ ≫ completionUnit p Y = completionUnit p X ≫ (completionFunctor p).map φ := by
  refine (comp_totLift φ _).trans (Eq.trans ?_ (totLift_comp _ (resolutionMap (Ap.{u} p) φ)).symm)
  congr 1
  refine NatTrans.ext (funext fun n => ?_)
  change 𝟙 _ ≫ φ ≫ coaug (Ap.{u} p) Y n = 𝟙 _ ≫ coaug (Ap.{u} p) X n ≫ pwMap _ (n.len + 1) φ
  rw [Category.id_comp, Category.id_comp]
  exact (wordMap_natural (Ap.{u} p) X φ (Fin.elim0 : Fin 0 → Fin (n.len + 1))
    (monotone_elim0 _)).symm

/-- The unit as a natural transformation `𝟭 ⟶ (-)^_p`. -/
def completionUnitNatTrans [Fact p.Prime] : 𝟭 SSet.{u} ⟶ completionFunctor p where
  app := completionUnit p
  naturality _ _ φ := completionUnit_naturality p φ

/-- The topological completion as a functor `TopCat ⥤ SSet`. -/
def completionTopFunctor [Fact p.Prime] : TopCat.{u} ⥤ SSet.{u} := TopCat.toSSet ⋙ completionFunctor p

/-- The literal `𝔽_p` version in universe `0`: `X^_p = Tot(C^•_{A_{ZMod p}} X)`. -/
def completion₀ (p : ℕ) [Fact p.Prime] (X : SSet.{0}) : SSet.{0} :=
  Tot.obj (resolution (simplicialMonad (ZMod p)) X)

/-- Its unit, induced by the coaugmentation of the resolution. -/
def completionUnit₀ (p : ℕ) [Fact p.Prime] (X : SSet.{0}) : X ⟶ completion₀ p X :=
  totLift (augmentedResolution (simplicialMonad (ZMod p)) X).hom

end StableAdams.ArithmeticFractureSquare.Totalization
