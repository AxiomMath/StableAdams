module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.LocallyFiniteTypeDomain
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ActionNerveQuasiProjective
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.FiniteSubsetAffine
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The unnormalized Γ-diagram of an unbased functor on the locally-finite-type domain

For a graded permutative category `P` of right actions internal to schemes over `Spec ℂ` with
paper factors (`GoodFactors P`) and an arbitrary functor `E : LFTSimp ⥤ SSet.{v}` (in any universe
`v`; for `Ét_C` on `Scheme.{0}` models, `v = 1`):

* `rigL P hP J S`: the rigid diagonal action nerve `Δ ∘ N 𝒜_J^S` as an object of `LFTSimp`; its
  membership is proved degreewise from the paper factors (`lft_rigN`), not from object schemes;
  `fullL = rigL _ _ J univ` is the full diagonal nerve;
* `pieceL f a`: the actual May map `(F_d, H_d)` of `d = toPtMap f` on the `a`-summand, in `LFTSimp`;
* `preGamma P hP E : FinPt ⥤ SSet.{v}`, `𝐧 ↦ ∐_{I ∈ ℕⁿ} E(Δ ∘ N 𝒜_I)`: the exact finite pointed index
  category, all-rank coproduct indexing, simplicial operators and May maps; no pointing is used;
* rigid sections `rigSecL P hP hpt E J : 𝓕(𝐧) ⥤ SSet.{v}` and their split inclusions, the rigid May
  lifts, the restriction square into the full nerve, and the raising/lowering compatibilities,
  obtained by applying `E` to the nerve-level identities.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory Opposite


namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat StrictPermCat

variable (P : GradedPermCat (Over specC)) (hP : GoodFactors P)

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
include hP in
/-- Every degree of every rigid diagonal action nerve is locally of finite type over `Spec ℂ`. -/
theorem lft_rigN {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : IsLFT (rigN P J S) := fun s =>
  (goodOver_nerve hP J s S s.unop.len).locallyOfFiniteType

/-- The rigid diagonal action nerve as an object of the domain. -/
noncomputable def rigL {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : LFTSimp := ⟨rigN P J S, lft_rigN P hP J S⟩

lemma rigL_obj {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : (rigL P hP J S).obj = rigN P J S := rfl

/-- The full diagonal action nerve as an object of the domain. -/
noncomputable abbrev fullL {n : ℕ} (J : Fin n → ℕ) : LFTSimp := rigL P hP J Finset.univ

lemma fs_eqToHom_hom {X Y : LFTSimp} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  subst h; rfl

/-- The May map on the `a`-summand, in the domain. -/
noncomputable def pieceL {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    fullL P hP (vecI a) ⟶ fullL P hP (vecI (MonoidGamma.push f a)) :=
  ObjectProperty.homMk (gammaPiece P f a)

lemma pieceL_id (X : FinPt) (a : MonoidGamma.Vec ℕ X) :
    pieceL P hP (𝟙 X) a ≫ eqToHom (congrArg (fun a => fullL P hP (vecI a)) (MonoidGamma.push_id a)) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, fs_eqToHom_hom]
  exact piece_id P X a

lemma pieceL_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (a : MonoidGamma.Vec ℕ X) :
    pieceL P hP (f ≫ g) a ≫ eqToHom (congrArg (fun a => fullL P hP (vecI a)) (MonoidGamma.push_comp f g a)) =
      pieceL P hP f a ≫ pieceL P hP g (MonoidGamma.push f a) := by
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, fs_eqToHom_hom]
  exact piece_comp P f g a

/-! ### The unnormalized diagram -/

variable (E : LFTSimp ⥤ SSet.{v})

/-- The summands. -/
abbrev Summ (X : FinPt) (k : SimplexCategoryᵒᵖ) : Type v :=
  Σ a : MonoidGamma.Vec ℕ X, (E.obj (fullL P hP (vecI a))).obj k

lemma sigma_ext_L {V : Type} (Fam : V → LFTSimp) {k : SimplexCategoryᵒᵖ} {a b : V}
    (h : a = b) (x : (E.obj (Fam a)).obj k) (y : (E.obj (Fam b)).obj k)
    (hxy : (E.map (eqToHom (congrArg Fam h))).app k x = y) :
    (⟨a, x⟩ : Σ v, (E.obj (Fam v)).obj k) = ⟨b, y⟩ := by
  subst h
  rw [eqToHom_refl, E.map_id] at hxy
  subst hxy
  rfl

/-- The simplicial structure of the summands. -/
noncomputable def levelMap (X : FinPt) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    Summ P hP E X k → Summ P hP E X k' :=
  fun | ⟨a, x⟩ => ⟨a, (E.obj (fullL P hP (vecI a))).map θ x⟩

lemma levelMap_mk (X : FinPt) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (a : MonoidGamma.Vec ℕ X)
    (x : (E.obj (fullL P hP (vecI a))).obj k) :
    levelMap P hP E X θ ⟨a, x⟩ = ⟨a, (E.obj (fullL P hP (vecI a))).map θ x⟩ := rfl

/-- The simplicial set `∐_{I ∈ ℕⁿ} E(Δ ∘ N 𝒜_I)`. -/
noncomputable def preObj (X : FinPt) : SSet.{v} where
  obj k := Summ P hP E X k
  map θ := TypeCat.ofHom (levelMap P hP E X θ)
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨a, x⟩ := p
    show levelMap P hP E X (𝟙 k) ⟨a, x⟩ = ⟨a, x⟩
    rw [levelMap_mk, Functor.map_id_apply]
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨a, x⟩ := p
    show levelMap P hP E X (θ ≫ θ') ⟨a, x⟩ = levelMap P hP E X θ' (levelMap P hP E X θ ⟨a, x⟩)
    rw [levelMap_mk, levelMap_mk, levelMap_mk, Functor.map_comp_apply]

/-- The structure map of a based map on the summands: `E` of the actual May map. -/
noncomputable def mapFun {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) :
    Summ P hP E X k → Summ P hP E Y k :=
  fun | ⟨a, x⟩ => ⟨MonoidGamma.push f a, (E.map (pieceL P hP f a)).app k x⟩

lemma mapFun_mk {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) (a : MonoidGamma.Vec ℕ X)
    (x : (E.obj (fullL P hP (vecI a))).obj k) :
    mapFun P hP E f k ⟨a, x⟩ = ⟨MonoidGamma.push f a, (E.map (pieceL P hP f a)).app k x⟩ := rfl

lemma mapFun_natural {X Y : FinPt} (f : X ⟶ Y) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (p : Summ P hP E X k) :
    levelMap P hP E Y θ (mapFun P hP E f k p) = mapFun P hP E f k' (levelMap P hP E X θ p) := by
  obtain ⟨a, x⟩ := p
  rw [mapFun_mk, levelMap_mk, levelMap_mk, mapFun_mk, ← NatTrans.naturality_apply (E.map (pieceL P hP f a)) θ x]

lemma mapFun_id (X : FinPt) (k : SimplexCategoryᵒᵖ) (p : Summ P hP E X k) : mapFun P hP E (𝟙 X) k p = p := by
  obtain ⟨a, x⟩ := p
  rw [mapFun_mk]
  refine sigma_ext_L E (fun a => fullL P hP (vecI a)) (MonoidGamma.push_id a) _ _ ?_
  rw [← NatTrans.comp_app_apply, ← E.map_comp, pieceL_id, E.map_id]
  rfl

lemma mapFun_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (k : SimplexCategoryᵒᵖ) (p : Summ P hP E X k) :
    mapFun P hP E (f ≫ g) k p = mapFun P hP E g k (mapFun P hP E f k p) := by
  obtain ⟨a, x⟩ := p
  rw [mapFun_mk, mapFun_mk, mapFun_mk]
  refine sigma_ext_L E (fun a => fullL P hP (vecI a)) (MonoidGamma.push_comp f g a) _ _ ?_
  rw [← NatTrans.comp_app_apply, ← E.map_comp, pieceL_comp, E.map_comp, NatTrans.comp_app_apply]

/-- **The unnormalized Γ-diagram** `𝐧 ↦ ∐_{I ∈ ℕⁿ} E(Δ ∘ N 𝒜_I)` on all based maps of finite
pointed sets, through the actual May maps. -/
noncomputable def preGamma : FinPt ⥤ SSet.{v} where
  obj X := preObj P hP E X
  map {X Y} f :=
    { app := fun k => TypeCat.ofHom (mapFun P hP E f k)
      naturality := fun k k' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        exact (mapFun_natural P hP E f θ p).symm }
  map_id X := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => mapFun_id P hP E X k p)
  map_comp f g := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => mapFun_comp P hP E f g k p)

lemma preGamma_map_app {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) (p : Summ P hP E X k) :
    ((preGamma P hP E).map f).app k p = mapFun P hP E f k p := rfl

lemma preGamma_obj_map {X : FinPt} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (p : Summ P hP E X k) :
    ((preGamma P hP E).obj X).map θ p = levelMap P hP E X θ p := rfl

/-! ### Rigid sections -/

variable {P} (hpt : P.BasepointFixed)

/-- The rigid insertion `R ⊆ S`, in the domain. -/
noncomputable def insL {n : ℕ} (J : Fin n → ℕ) {R S : Finset (Fin n)} :
    rigL P hP J R ⟶ rigL P hP J S := ObjectProperty.homMk (insSimpCoord P J hpt R S).diagHom

/-- The rigid retraction `R ⊆ S`, in the domain. -/
noncomputable def retrL {n : ℕ} (J : Fin n → ℕ) {R S : Finset (Fin n)} (h : R ⊆ S) :
    rigL P hP J S ⟶ rigL P hP J R := ObjectProperty.homMk (retrSimpCoord P J h).diagHom

lemma insL_retrL {n : ℕ} (J : Fin n → ℕ) {R S : Finset (Fin n)} (h : R ⊆ S) :
    insL hP hpt J ≫ retrL hP J h = 𝟙 _ :=
  ObjectProperty.hom_ext _ (ins_retr_diag hpt J h)

variable {m n : ℕ} {I : Fin m → ℕ} (d : PtMap m n)

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
