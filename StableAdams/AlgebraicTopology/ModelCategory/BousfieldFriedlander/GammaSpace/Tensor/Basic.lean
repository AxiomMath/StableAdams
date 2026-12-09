module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewisePushoutProduct
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tensors and the simplicial natural-transformation complex of reduced Γ-diagrams


* `smashR Y = (-) ∧ Y` on pointed simplicial sets;
* the pointwise tensor `A ⊗ K = A ∧ K₊`, i.e. `(A ⊗ K)(S) = A(S) ∧ K₊` (`tensObj`, bifunctor
  `tensG`); it preserves reduction;
* the simplicial natural-transformation complex `𝓜(A, B)` with
  `𝓜(A, B)_d = Nat_*(A ⊗ Δ[d], B)` *literally* (`mapC`, bifunctor `mapG`), simplicial
  operators acting by precomposition with `A ⊗ Δ[θ]`;
* the tensor adjunction `Nat_*(A ⊗ K, B) ≃ sSet(K, 𝓜(A, B))` (`mapEquiv`), natural in all three
  variables, packaged as Mathlib's parametrized adjunction `tensG ⊣₂ mapG` (`mapAdj₂`).

The transpose of `φ : A ⊗ K → B` sends `k ∈ K_d` to `(A ⊗ k) ≫ φ`; the inverse is built from the
pointed currying `Hom_*(Y ∧ K₊, Z) ≃ Hom_*(K₊, M(Y, Z)) ≃ sSet(K, M(Y, Z))`
(`StableAdams.GammaSpaceHomotopyTheory.PtSSet.curryEquiv`, `plusEquiv`) through the evaluation `𝓜(A, B) → M(A(S), B(S))`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PtSSet PointedSimplicialSetModel.PointedModel SSet

lemma TypeHomExt {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
  ext x; exact h x

/-! ### `(-) ∧ Y` -/

lemma smashMap_id (X Y : PtSSet.{u}) : smashMap (𝟙 X) (𝟙 Y) = 𝟙 (smash X Y) :=
  NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)

/-- The functor `(-) ∧ Y`. -/
@[simps]
def smashR (Y : PtSSet.{u}) : PtSSet.{u} ⥤ PtSSet.{u} where
  obj X := smash X Y
  map f := smashMap f (𝟙 Y)
  map_id X := smashMap_id X Y
  map_comp f g := by rw [smashMap_comp, Category.comp_id]

lemma isReduced_comp_smashR {A : FinPt ⥤ PtSSet.{u}} (hA : StableAdams.GammaSpaceHomotopyTheory.IsReduced A) (Y : PtSSet.{u}) :
    StableAdams.GammaSpaceHomotopyTheory.IsReduced (A ⋙ smashR Y) := by
  intro K
  refine ⟨fun z z' => ?_⟩
  have h : ∀ z : ((A ⋙ smashR Y).obj (FinPt.of 0)).obj K, z = ((smash _ Y).obj K).point := by
    intro z
    obtain ⟨x, y, rfl⟩ := PointedSmash.mk_surjective z
    have : x = ((A.obj (FinPt.of 0)).obj K).point := (hA K).elim _ _
    subst this
    exact PointedSmash.mk_point_left _
  rw [h z, h z']

/-! ### The tensor `A ⊗ K = A ∧ K₊` -/

/-- **The pointwise tensor** `(A ⊗ K)(S) = A(S) ∧ K₊`. -/
abbrev tensObj (A : GammaSpace.{u}) (K : SSet.{u}) : GammaSpace.{u} :=
  ⟨A.obj ⋙ smashR (plus.obj K), isReduced_comp_smashR A.property _⟩

@[simp] lemma tensObj_obj_obj (A : GammaSpace.{u}) (K : SSet.{u}) (S : FinPt) :
    (tensObj A K).obj.obj S = smash (A.obj.obj S) (plus.obj K) := rfl

/-- `A ⊗ j`. -/
def tensMapR (A : GammaSpace.{u}) {K L : SSet.{u}} (j : K ⟶ L) : tensObj A K ⟶ tensObj A L :=
  ObjectProperty.homMk
    { app := fun S => smashMap (𝟙 _) (plus.map j)
      naturality := fun S S' g => by
        change smashMap (A.obj.map g) (𝟙 _) ≫ smashMap (𝟙 _) (plus.map j) =
          smashMap (𝟙 _) (plus.map j) ≫ smashMap (A.obj.map g) (𝟙 _)
        rw [smashMap_comp, smashMap_comp, Category.id_comp, Category.comp_id, Category.id_comp,
          Category.comp_id] }

/-- `f ⊗ K`. -/
def tensMapL {A A' : GammaSpace.{u}} (f : A ⟶ A') (K : SSet.{u}) : tensObj A K ⟶ tensObj A' K :=
  ObjectProperty.homMk
    { app := fun S => smashMap (f.hom.app S) (𝟙 _)
      naturality := fun S S' g => by
        change smashMap (A.obj.map g) (𝟙 _) ≫ smashMap (f.hom.app S') (𝟙 _) =
          smashMap (f.hom.app S) (𝟙 _) ≫ smashMap (A'.obj.map g) (𝟙 _)
        rw [smashMap_comp, smashMap_comp, f.hom.naturality] }

@[simp] lemma tensMapR_app (A : GammaSpace.{u}) {K L : SSet.{u}} (j : K ⟶ L) (S : FinPt) :
    (tensMapR A j).hom.app S = smashMap (𝟙 _) (plus.map j) := rfl

@[simp] lemma tensMapL_app {A A' : GammaSpace.{u}} (f : A ⟶ A') (K : SSet.{u}) (S : FinPt) :
    (tensMapL f K).hom.app S = smashMap (f.hom.app S) (𝟙 _) := rfl

lemma tensMapR_comp (A : GammaSpace.{u}) {K L M : SSet.{u}} (j : K ⟶ L) (j' : L ⟶ M) :
    tensMapR A (j ≫ j') = tensMapR A j ≫ tensMapR A j' := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
  change smashMap (𝟙 _) (plus.map (j ≫ j')) = smashMap (𝟙 _) (plus.map j) ≫ smashMap (𝟙 _) _
  rw [smashMap_comp, Category.comp_id, Functor.map_comp]

lemma tensMapR_id (A : GammaSpace.{u}) (K : SSet.{u}) : tensMapR A (𝟙 K) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
  change smashMap (𝟙 _) (plus.map (𝟙 K)) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, smashMap_id]

lemma tensMapL_comp {A A' A'' : GammaSpace.{u}} (f : A ⟶ A') (f' : A' ⟶ A'') (K : SSet.{u}) :
    tensMapL (f ≫ f') K = tensMapL f K ≫ tensMapL f' K := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
  change smashMap ((f ≫ f').hom.app S) (𝟙 _) = smashMap (f.hom.app S) (𝟙 _) ≫ smashMap _ (𝟙 _)
  rw [smashMap_comp, Category.comp_id]; rfl

lemma tensMapL_id (A : GammaSpace.{u}) (K : SSet.{u}) : tensMapL (𝟙 A) K = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
  exact smashMap_id _ _

lemma tensMap_exchange {A A' : GammaSpace.{u}} (f : A ⟶ A') {K L : SSet.{u}} (j : K ⟶ L) :
    tensMapR A j ≫ tensMapL f L = tensMapL f K ≫ tensMapR A' j := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
  change smashMap (𝟙 _) (plus.map j) ≫ smashMap (f.hom.app S) (𝟙 _) =
    smashMap (f.hom.app S) (𝟙 _) ≫ smashMap (𝟙 _) (plus.map j)
  rw [smashMap_comp, smashMap_comp, Category.id_comp, Category.comp_id, Category.id_comp,
    Category.comp_id]

/-! ### Pointed currying through `K₊` -/

section Phi

variable {Y Y' Z Z' : PtSSet.{u}} {K K' : SSet.{u}}

/-- `Hom_*(Y ∧ K₊, Z) ≃ Hom_*(K₊, M(Y, Z)) ≃ sSet(K, M(Y, Z))`. -/
def Φ : (smash Y (plus.obj K) ⟶ Z) ≃ (K ⟶ toSSet.obj (mapObj Y Z)) :=
  curryEquiv.trans plusEquiv

lemma Φ_natK (g : K' ⟶ K) (f : smash Y (plus.obj K) ⟶ Z) :
    Φ (smashMap (𝟙 Y) (plus.map g) ≫ f) = g ≫ Φ f := by
  change plusEquiv (curryEquiv _) = _
  rw [curry_smashMap_right]
  rfl

lemma Φ_natZ (f : smash Y (plus.obj K) ⟶ Z) (h : Z ⟶ Z') :
    Φ (f ≫ h) = Φ f ≫ toSSet.map (mapObjMap h) := rfl

lemma Φ_pre (a : Y' ⟶ Y) (f : smash Y (plus.obj K) ⟶ Z) :
    Φ (smashMap a (𝟙 _) ≫ f) = Φ f ≫ toSSet.map (mapPre a Z) := rfl

end Phi

/-! ### The natural-transformation complex `𝓜(A, B)_d = Nat_*(A ⊗ Δ[d], B)` -/

/-- **The simplicial natural-transformation complex** `𝓜(A, B)`, with
`𝓜(A, B)_d = Nat_*(A ⊗ Δ[d], B)` and `θ^*φ = (A ⊗ Δ[θ]) ≫ φ`. -/
abbrev mapC (A X : GammaSpace.{u}) : SSet.{u} where
  obj U := tensObj A (SSet.stdSimplex.obj U.unop) ⟶ X
  map θ := ↾fun φ => tensMapR A (SSet.stdSimplex.map θ.unop) ≫ φ
  map_id U := by
    refine TypeHomExt fun φ => ?_
    change tensMapR A (SSet.stdSimplex.map (𝟙 _)) ≫ φ = φ
    rw [CategoryTheory.Functor.map_id, tensMapR_id, Category.id_comp]
  map_comp θ θ' := by
    refine TypeHomExt fun φ => ?_
    change tensMapR A (SSet.stdSimplex.map (θ'.unop ≫ θ.unop)) ≫ φ =
      tensMapR A (SSet.stdSimplex.map θ'.unop) ≫ tensMapR A (SSet.stdSimplex.map θ.unop) ≫ φ
    rw [Functor.map_comp, tensMapR_comp, Category.assoc]

lemma mapC_map_apply (A X : GammaSpace.{u}) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (φ : (mapC A X).obj U) :
    (mapC A X).map θ φ = tensMapR A (SSet.stdSimplex.map θ.unop) ≫ φ := rfl

/-- Postcomposition on `𝓜`. -/
def mapPost (A : GammaSpace.{u}) {X X' : GammaSpace.{u}} (g : X ⟶ X') : mapC A X ⟶ mapC A X' where
  app U := ↾fun φ => φ ≫ g
  naturality U V θ := TypeHomExt fun φ => by
    change (tensMapR A (SSet.stdSimplex.map θ.unop) ≫ φ) ≫ g = tensMapR A _ ≫ (φ ≫ g)
    exact Category.assoc _ _ _

/-- Precomposition on `𝓜`. -/
def mapPreC {A A' : GammaSpace.{u}} (f : A ⟶ A') (X : GammaSpace.{u}) : mapC A' X ⟶ mapC A X where
  app U := ↾fun φ => tensMapL f _ ≫ φ
  naturality U V θ := TypeHomExt fun φ => by
    change tensMapL f _ ≫ tensMapR A' (SSet.stdSimplex.map θ.unop) ≫ φ =
      tensMapR A (SSet.stdSimplex.map θ.unop) ≫ tensMapL f _ ≫ φ
    rw [← Category.assoc, ← tensMap_exchange, Category.assoc]

/-! ### The adjunction `Nat_*(A ⊗ K, X) ≃ sSet(K, 𝓜(A, X))` -/

section Adj

variable (A : GammaSpace.{u}) {K : SSet.{u}} {X : GammaSpace.{u}}

/-- Evaluation at `S`: `𝓜(A, X) → M(A(S), X(S))`. -/
def evS (A X : GammaSpace.{u}) (S : FinPt) :
    mapC A X ⟶ toSSet.obj (mapObj (A.obj.obj S) (X.obj.obj S)) where
  app U := ↾fun φ => SSet.yonedaEquiv (Φ (φ.hom.app S))
  naturality U V θ := by
    refine TypeHomExt fun φ => ?_
    change SSet.yonedaEquiv (Φ (smashMap (𝟙 _) (plus.map (SSet.stdSimplex.map θ.unop)) ≫ φ.hom.app S)) =
      (toSSet.obj (mapObj (A.obj.obj S) (X.obj.obj S))).map θ (SSet.yonedaEquiv (Φ (φ.hom.app S)))
    rw [Φ_natK, ← yonedaEquiv_naturality]
    rfl

lemma yonedaEquiv_symm_comp' {L Z : SSet.{u}} {n : SimplexCategory} (k : L.obj (op n)) (f : L ⟶ Z) :
    SSet.yonedaEquiv.symm k ≫ f = SSet.yonedaEquiv.symm (f.app _ k) :=
  SSet.yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

lemma yk_evS (ψ : K ⟶ mapC A X) (S : FinPt) {n : SimplexCategory} (k : K.obj (op n)) :
    SSet.yonedaEquiv.symm k ≫ ψ ≫ evS A X S = Φ ((ψ.app _ k).hom.app S) := by
  rw [yonedaEquiv_symm_comp']
  exact Equiv.symm_apply_apply _ _

/-- The transpose `Nat_*(A ⊗ K, X) → sSet(K, 𝓜(A, X))`, `k ↦ (A ⊗ k) ≫ φ`. -/
def toMap (φ : tensObj A K ⟶ X) : K ⟶ mapC A X where
  app U := ↾fun k => tensMapR A (SSet.yonedaEquiv.symm k) ≫ φ
  naturality U V θ := by
    refine TypeHomExt fun k => ?_
    change tensMapR A (SSet.yonedaEquiv.symm (K.map θ k)) ≫ φ =
      tensMapR A (SSet.stdSimplex.map θ.unop) ≫ tensMapR A (SSet.yonedaEquiv.symm k) ≫ φ
    rw [← Category.assoc, ← tensMapR_comp, yonedaEquiv_symm_naturality_left]
    rfl

lemma evS_pre {S S' : FinPt} (g : S ⟶ S') :
    evS A X S' ≫ toSSet.map (mapPre (A.obj.map g) (X.obj.obj S')) =
      evS A X S ≫ toSSet.map (mapObjMap (X.obj.map g)) := by
  refine NatTrans.ext (funext fun U => TypeHomExt fun φ => ?_)
  change ((toSSet.map (mapPre (A.obj.map g) (X.obj.obj S'))).app U)
      (SSet.yonedaEquiv (Φ (φ.hom.app S'))) =
    ((toSSet.map (mapObjMap (X.obj.map g))).app U) (SSet.yonedaEquiv (Φ (φ.hom.app S)))
  rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, ← Φ_pre, ← Φ_natZ]
  congr 2
  exact φ.hom.naturality g

/-- The inverse transpose `sSet(K, 𝓜(A, X)) → Nat_*(A ⊗ K, X)`. -/
def ofMap (ψ : K ⟶ mapC A X) : tensObj A K ⟶ X :=
  ObjectProperty.homMk
    { app := fun S => Φ.symm (ψ ≫ evS A X S)
      naturality := fun S S' g => by
        change smashMap (A.obj.map g) (𝟙 _) ≫ Φ.symm (ψ ≫ evS A X S') =
          Φ.symm (ψ ≫ evS A X S) ≫ X.obj.map g
        apply Φ.injective
        rw [Φ_pre, Φ_natZ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc,
          Category.assoc, evS_pre] }

lemma toMap_evS (φ : tensObj A K ⟶ X) (S : FinPt) :
    toMap A φ ≫ evS A X S = Φ (φ.hom.app S) := by
  refine NatTrans.ext (funext fun U => TypeHomExt fun k => ?_)
  change SSet.yonedaEquiv (Φ (smashMap (𝟙 _) (plus.map (SSet.yonedaEquiv.symm k)) ≫ φ.hom.app S)) =
    (Φ (φ.hom.app S)).app U k
  rw [Φ_natK, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- **The tensor/mapping-complex transpose** `Nat_*(A ⊗ K, X) ≃ sSet(K, 𝓜(A, X))`. -/
def mapEquiv (A : GammaSpace.{u}) (K : SSet.{u}) (X : GammaSpace.{u}) :
    (tensObj A K ⟶ X) ≃ (K ⟶ mapC A X) where
  toFun := toMap A
  invFun := ofMap A
  left_inv φ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
    change Φ.symm (toMap A φ ≫ evS A X S) = φ.hom.app S
    rw [toMap_evS, Equiv.symm_apply_apply]
  right_inv ψ := by
    refine NatTrans.ext (funext fun U => TypeHomExt fun k => ?_)
    change tensMapR A (SSet.yonedaEquiv.symm k) ≫ ofMap A ψ = ψ.app U k
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
    change smashMap (𝟙 _) (plus.map (SSet.yonedaEquiv.symm k)) ≫ Φ.symm (ψ ≫ evS A X S) =
      (ψ.app U k).hom.app S
    apply Φ.injective
    rw [Φ_natK, Equiv.apply_symm_apply, yk_evS]

lemma mapEquiv_apply_app (φ : tensObj A K ⟶ X) (U : SimplexCategoryᵒᵖ) (k : K.obj U) :
    (mapEquiv A K X φ).app U k = tensMapR A (SSet.yonedaEquiv.symm k) ≫ φ := rfl

lemma mapEquiv_natK {K' : SSet.{u}} (h : K' ⟶ K) (φ : tensObj A K ⟶ X) :
    mapEquiv A K' X (tensMapR A h ≫ φ) = h ≫ mapEquiv A K X φ := by
  refine NatTrans.ext (funext fun U => TypeHomExt fun k => ?_)
  change tensMapR A (SSet.yonedaEquiv.symm k) ≫ tensMapR A h ≫ φ =
    tensMapR A (SSet.yonedaEquiv.symm (h.app U k)) ≫ φ
  rw [← Category.assoc, ← tensMapR_comp, yonedaEquiv_symm_comp']

end Adj

end StableAdams.SectionedFibrationClassification.BFGamma
