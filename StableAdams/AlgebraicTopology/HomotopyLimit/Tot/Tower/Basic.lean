module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplexCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DegreeExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Truncated totalizations and the Tot tower

For an object property `P` of `Δ` (a set of degrees), `totP P Z` is the simplicial set whose
`r`-simplices are the compatible families indexed by `P`:
`z_n : Δ[r] ⊗ Δ[n] ⟶ Z^n` for `[n] ∈ P`, with `z_n ≫ Z(α) = (Δ[r] ◁ Δ[α]) ≫ z_m` for every
`α : [n] ⟶ [m]` between objects of `P`; i.e. maps of `P`-indexed diagrams
`P.ι ⋙ (Δ[r] ⊗ Δ[•]) ⟶ P.ι ⋙ Z`.

For `P = {[n] | n ≤ s}` this is the `s`-th stage `Tot_s Z` of the Bousfield–Kan tower: since
`sk_s Δ[•]` is the left Kan extension of the restriction of `Δ[•]` to `Δ_{≤ s}`, these families are
exactly the maps `sk_s Δ[•] ⊗ Δ[r] ⟶ Z` (that comparison with the skeleton is not formalized here;
the families are the definition).

* `totP`, `TotP`: the truncated totalization, functorial in `Z`;
* `totPRestr`: restriction `Tot_Q Z ⟶ Tot_P Z` for `P ≤ Q`, natural in `Z`;
* `totToTotP`: restriction `Tot Z ⟶ Tot_P Z`;
* `TotS s`, `totTower Z`: the tower `… ⟶ Tot_{s+1} Z ⟶ Tot_s Z ⟶ … ⟶ Tot_0 Z`;
* `totTowerCone`, `totTowerIsLimit`: `Tot Z = lim_s Tot_s Z` (a limit cone in `SSet`).
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

/-! ### Truncated totalization -/

section TotP

variable (P : ObjectProperty SimplexCategory)

/-- The truncated totalization: `r`-simplices are maps of `P`-indexed diagrams
`P.ι ⋙ cyl r ⟶ P.ι ⋙ Z`. -/
def totP (Z : CosimplicialObject SSet.{u}) : SSet.{u} where
  obj r := P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ Z
  map f := TypeCat.ofHom fun z => Functor.whiskerLeft P.ι (cyl.map f.unop) ≫ z
  map_id r := TypeCat.homEquiv.injective <| funext fun z => by
    change Functor.whiskerLeft P.ι (cyl.map (𝟙 r.unop)) ≫ z = z
    rw [cyl.map_id, Functor.whiskerLeft_id', Category.id_comp]
  map_comp f g := TypeCat.homEquiv.injective <| funext fun z => by
    change Functor.whiskerLeft P.ι (cyl.map (g.unop ≫ f.unop)) ≫ z =
      Functor.whiskerLeft P.ι (cyl.map g.unop) ≫ Functor.whiskerLeft P.ι (cyl.map f.unop) ≫ z
    rw [cyl.map_comp, Functor.whiskerLeft_comp, Category.assoc]

/-- `totP P` as a functor, maps acting by postcomposition. -/
def TotP : CosimplicialObject SSet.{u} ⥤ SSet.{u} where
  obj := totP P
  map g :=
    { app _ := TypeCat.ofHom fun z => z ≫ Functor.whiskerLeft P.ι g
      naturality _ _ _ := by ext z; exact Category.assoc _ _ _ }
  map_id Z := by ext r z; exact Category.comp_id z
  map_comp f g := by
    ext r z
    exact (Category.assoc z (Functor.whiskerLeft P.ι f) (Functor.whiskerLeft P.ι g)).symm

@[simp]
lemma TotP_obj_obj (Z : CosimplicialObject SSet.{u}) (r : SimplexCategoryᵒᵖ) :
    ((TotP P).obj Z).obj r = (P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ Z) := rfl

lemma TotP_obj_map_app (Z : CosimplicialObject SSet.{u}) {r r' : SimplexCategoryᵒᵖ}
    (f : r ⟶ r') (z : ((TotP P).obj Z).obj r) (n : P.FullSubcategory) :
    (((TotP P).obj Z).map f z : P.ι ⋙ cyl.obj r'.unop ⟶ P.ι ⋙ Z).app n =
      SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj n.obj ≫
        (z : P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ Z).app n := rfl

lemma TotP_map_app_app {Z W : CosimplicialObject SSet.{u}} (g : Z ⟶ W) (r : SimplexCategoryᵒᵖ)
    (z : ((TotP P).obj Z).obj r) (n : P.FullSubcategory) :
    (((TotP P).map g).app r z : P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ W).app n =
      (z : P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ Z).app n ≫ g.app n.obj := rfl

/-- Restriction of a transformation of `Q`-indexed diagrams to `P ≤ Q`. -/
@[simps]
def resP {P Q : ObjectProperty SimplexCategory} (h : P ≤ Q) {F G : SimplexCategory ⥤ SSet.{u}}
    (z : Q.ι ⋙ F ⟶ Q.ι ⋙ G) : P.ι ⋙ F ⟶ P.ι ⋙ G where
  app y := z.app ⟨y.obj, h _ y.property⟩
  naturality y y' f := z.naturality (X := ⟨y.obj, h _ y.property⟩)
    (Y := ⟨y'.obj, h _ y'.property⟩) (ObjectProperty.homMk f.hom)

lemma resP_comp {P Q : ObjectProperty SimplexCategory} (h : P ≤ Q)
    {F G H : SimplexCategory ⥤ SSet.{u}} (z : Q.ι ⋙ F ⟶ Q.ι ⋙ G) (w : Q.ι ⋙ G ⟶ Q.ι ⋙ H) :
    resP h (z ≫ w) = resP h z ≫ resP h w := rfl

lemma resP_resP {P Q S : ObjectProperty SimplexCategory} (h : P ≤ Q) (h' : Q ≤ S)
    {F G : SimplexCategory ⥤ SSet.{u}} (z : S.ι ⋙ F ⟶ S.ι ⋙ G) :
    resP h (resP h' z) = resP (h.trans h') z := rfl

lemma resP_refl {F G : SimplexCategory ⥤ SSet.{u}} (z : P.ι ⋙ F ⟶ P.ι ⋙ G) :
    resP (le_refl P) z = z := rfl

lemma resP_whiskerLeft {P Q : ObjectProperty SimplexCategory} (h : P ≤ Q)
    {F G : SimplexCategory ⥤ SSet.{u}} (g : F ⟶ G) :
    resP h (Functor.whiskerLeft Q.ι g) = Functor.whiskerLeft P.ι g := rfl

/-- **Restriction `Tot_Q Z ⟶ Tot_P Z`** for `P ≤ Q`, natural in `Z`. -/
def totPRestr {P Q : ObjectProperty SimplexCategory} (h : P ≤ Q) : TotP.{u} Q ⟶ TotP.{u} P where
  app _ :=
    { app _ := TypeCat.ofHom fun z => resP h z
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

lemma totPRestr_app_app {P Q : ObjectProperty SimplexCategory} (h : P ≤ Q)
    (Z : CosimplicialObject SSet.{u}) (r : SimplexCategoryᵒᵖ) (z : ((TotP Q).obj Z).obj r) :
    ((totPRestr h).app Z).app r z = resP h z := rfl

lemma totPRestr_refl : totPRestr.{u} (le_refl P) = 𝟙 _ := rfl

lemma totPRestr_comp {P Q S : ObjectProperty SimplexCategory} (h : P ≤ Q) (h' : Q ≤ S) :
    totPRestr.{u} h' ≫ totPRestr h = totPRestr (h.trans h') := rfl

/-- **Restriction `Tot Z ⟶ Tot_P Z`**, natural in `Z`. -/
def totToTotP : Tot.{u} ⟶ TotP.{u} P where
  app Z :=
    { app _ := TypeCat.ofHom fun z => Functor.whiskerLeft P.ι (z : cyl.obj _ ⟶ Z)
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

lemma totToTotP_app_app (Z : CosimplicialObject SSet.{u}) (r : SimplexCategoryᵒᵖ)
    (z : (Tot.obj Z).obj r) :
    ((totToTotP P).app Z).app r z = Functor.whiskerLeft P.ι (z : cyl.obj _ ⟶ Z) := rfl

lemma totToTotP_comp_totPRestr {P Q : ObjectProperty SimplexCategory} (h : P ≤ Q) :
    totToTotP.{u} Q ≫ totPRestr h = totToTotP P := rfl

end TotP

/-! ### The Tot tower -/

/-- The degrees `≤ s`, i.e. `Δ_{≤ s}` (`Reedy.le` for the Reedy structure of `Δ`). -/
abbrev degLE (s : ℕ) : ObjectProperty SimplexCategory := Reedy.le reedy s

lemma degLE_mono {s t : ℕ} (h : s ≤ t) : degLE s ≤ degLE t :=
  fun _ (hx : _ ≤ s) => (hx.trans h : _ ≤ t)

/-- The degrees `< n`. -/
abbrev degLT (n : ℕ) : ObjectProperty SimplexCategory := Reedy.lt reedy n

lemma degLT_le_degLE (n : ℕ) : degLT n ≤ degLE n := Reedy.lt_le reedy n

/-- **`Tot_s`**: families on `Δ_{≤ s}`. -/
abbrev TotS (s : ℕ) : CosimplicialObject SSet.{u} ⥤ SSet.{u} := TotP (degLE s)

/-- The tower map `Tot_t Z ⟶ Tot_s Z` for `s ≤ t`, natural in `Z`. -/
abbrev totSRestr {s t : ℕ} (h : s ≤ t) : TotS.{u} t ⟶ TotS.{u} s := totPRestr (degLE_mono h)

/-- The tower map `Tot_{s+1} Z ⟶ Tot_s Z`. -/
abbrev totSSucc (s : ℕ) : TotS.{u} (s + 1) ⟶ TotS.{u} s := totSRestr (Nat.le_succ s)

/-- The restriction `Tot Z ⟶ Tot_s Z`. -/
abbrev totToTotS (s : ℕ) : Tot.{u} ⟶ TotS.{u} s := totToTotP (degLE s)

lemma totToTotS_comp_totSRestr {s t : ℕ} (h : s ≤ t) :
    totToTotS.{u} t ≫ totSRestr h = totToTotS s := rfl

/-- **The Tot tower** `s ↦ Tot_s Z` as a functor `ℕᵒᵖ ⥤ SSet`. -/
def totTower (Z : CosimplicialObject SSet.{u}) : ℕᵒᵖ ⥤ SSet.{u} where
  obj s := (TotS s.unop).obj Z
  map f := (totSRestr (leOfHom f.unop)).app Z
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cone `Tot Z ⟶ Tot_s Z` over the tower. -/
def totTowerCone (Z : CosimplicialObject SSet.{u}) : Cone (totTower Z) where
  pt := Tot.obj Z
  π :=
    { app s := (totToTotS s.unop).app Z
      naturality _ _ _ := rfl }

lemma degLE_len (n : SimplexCategory) : degLE n.len n := le_refl n.len

/-- The family assembled from a cone over the tower. -/
def towerLiftApp (Z : CosimplicialObject SSet.{u}) (c : Cone (totTower Z))
    (r : SimplexCategoryᵒᵖ) (σ : c.pt.obj r) : cyl.obj r.unop ⟶ Z where
  app n := ((c.π.app (op n.len)).app r σ : (degLE n.len).ι ⋙ cyl.obj r.unop ⟶ _).app
    ⟨n, degLE_len n⟩
  naturality n m α := by
    have key : ∀ (N : ℕ) (hN : n.len ≤ N) (hM : m.len ≤ N),
        ((c.π.app (op n.len)).app r σ : (degLE n.len).ι ⋙ cyl.obj r.unop ⟶ _).app
            ⟨n, degLE_len n⟩ =
          ((c.π.app (op N)).app r σ : (degLE N).ι ⋙ cyl.obj r.unop ⟶ _).app ⟨n, hN⟩ ∧
        ((c.π.app (op m.len)).app r σ : (degLE m.len).ι ⋙ cyl.obj r.unop ⟶ _).app
            ⟨m, degLE_len m⟩ =
          ((c.π.app (op N)).app r σ : (degLE N).ι ⋙ cyl.obj r.unop ⟶ _).app ⟨m, hM⟩ := by
      intro N hN hM
      have e₁ := c.w (homOfLE hN).op
      have e₂ := c.w (homOfLE hM).op
      refine ⟨?_, ?_⟩
      · rw [← e₁]; rfl
      · rw [← e₂]; rfl
    obtain ⟨k₁, k₂⟩ := key (max n.len m.len) (le_max_left _ _) (le_max_right _ _)
    rw [k₁, k₂]
    exact ((c.π.app (op (max n.len m.len))).app r σ : (degLE _).ι ⋙ cyl.obj r.unop ⟶ _).naturality
      (X := ⟨n, le_max_left _ _⟩) (Y := ⟨m, le_max_right _ _⟩) (ObjectProperty.homMk α)

lemma cone_app_eq (Z : CosimplicialObject SSet.{u}) (c : Cone (totTower Z))
    (r : SimplexCategoryᵒᵖ) (σ : c.pt.obj r) (s : ℕ) (y : (degLE s).FullSubcategory) :
    ((c.π.app (op s)).app r σ : (degLE s).ι ⋙ cyl.obj r.unop ⟶ _).app y =
      ((c.π.app (op y.obj.len)).app r σ : (degLE y.obj.len).ι ⋙ cyl.obj r.unop ⟶ _).app
        ⟨y.obj, degLE_len y.obj⟩ := by
  have e := c.w (homOfLE (y.property : y.obj.len ≤ s)).op
  exact (congrArg (fun g => ((g.app r σ : (degLE y.obj.len).ι ⋙ cyl.obj r.unop ⟶ _)).app
    ⟨y.obj, degLE_len y.obj⟩) e).trans rfl

/-- **`Tot Z = lim_s Tot_s Z`**: the restrictions `Tot Z ⟶ Tot_s Z` form a limit cone. -/
def totTowerIsLimit (Z : CosimplicialObject SSet.{u}) : IsLimit (totTowerCone Z) where
  lift c :=
    { app r := TypeCat.ofHom fun σ => towerLiftApp Z c r σ
      naturality r r' f := by
        refine TypeCat.homEquiv.injective (funext fun σ => NatTrans.ext (funext fun n => ?_))
        change ((c.π.app (op n.len)).app r' (c.pt.map f σ) : (degLE n.len).ι ⋙ _ ⟶ _).app
            ⟨n, degLE_len n⟩ = _
        exact (congrArg (fun w => (w : (degLE n.len).ι ⋙ cyl.obj r'.unop ⟶ _).app
          ⟨n, degLE_len n⟩) (ConcreteCategory.congr_hom ((c.π.app (op n.len)).naturality f) σ)).trans rfl }
  fac c s := by
    ext r σ : 4
    refine NatTrans.ext (funext fun y => ?_)
    exact (cone_app_eq Z c r σ s.unop y).symm
  uniq c m hm := by
    ext r σ : 4
    refine NatTrans.ext (funext fun n => ?_)
    have := congrArg (fun g => ((g.app r σ : (degLE n.len).ι ⋙ cyl.obj r.unop ⟶ _)).app
      ⟨n, degLE_len n⟩) (hm (op n.len))
    exact this

end StableAdams.ArithmeticFractureSquare.BKCompleteness
