module

public import StableAdams.AlgebraicTopology.Quasicategory.Functor.CurryEvaluation
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Uncurrying and the exchange isomorphism of function complexes

`uncurryM g : K × X → E` for `g : X → E^K` (inverse to `curryM`), and the exchange isomorphism
`(E^A)^K ≅ (E^K)^A`: a simplex `K × Δ[n] → E^A` is a map `A × K × Δ[n] → E`, read as `A × Δ[n] → E^K`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace PW

open SSet FunComplex

/-- The identity simplex of `Δ[U]`. -/
abbrev idS (U : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj U.unop : SSet.{u}).obj U :=
  stdSimplex.objEquiv.symm (𝟙 U.unop)

/-- A pair as a simplex of a product. -/
def pairS {X Y : SSet.{u}} {U : SimplexCategoryᵒᵖ} (a : X.obj U) (b : Y.obj U) : (X ⊗ Y).obj U := (a, b)

/-- **Uncurrying** `X → E^K` into `K × X → E`. -/
noncomputable def uncurryM {K X E : SSet.{u}} (g : X ⟶ mapObj K E) : K ⊗ X ⟶ E where
  app U := ↾fun p => (g.app U p.2 : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E).app U (p.1, idS U)
  naturality U V θ := by
    ext ⟨k, x⟩
    change (g.app V (X.map θ x) : K ⊗ SSet.stdSimplex.obj V.unop ⟶ E).app V (K.map θ k, idS V) =
      E.map θ ((g.app U x : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E).app U (k, idS U))
    rw [NatTrans.naturality_apply g θ x]
    change (g.app U x : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E).app V
      (K.map θ k, (SSet.stdSimplex.map θ.unop).app V (idS V)) = _
    refine (congrArg (fun y => (g.app U x : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E).app V
      (pairS (X := K) (Y := SSet.stdSimplex.obj U.unop) (K.map θ k) y)) ?_).trans
      (NatTrans.naturality_apply (g.app U x : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E) θ
        (pairS (X := K) (Y := SSet.stdSimplex.obj U.unop) k (idS U)))
    rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]
    exact ((stdSimplex.map_objEquiv_symm (𝟙 U.unop) θ).trans (by rw [Category.comp_id])).symm

lemma curry_uncurry {K X E : SSet.{u}} (g : X ⟶ mapObj K E) : curryM (uncurryM g) = g := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change (K ◁ SSet.yonedaEquiv.symm x) ≫ uncurryM g = (g.app U x : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E)
  ext V ⟨k, t⟩
  change (g.app V ((SSet.yonedaEquiv.symm x).app V t) : K ⊗ SSet.stdSimplex.obj V.unop ⟶ E).app V (k, idS V) =
    (g.app U x : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E).app V (k, t)
  have ht : (SSet.yonedaEquiv.symm x).app V t = X.map (stdSimplex.objEquiv t).op x := by
    rw [← stdSimplex.objEquiv.symm_apply_apply t, yonedaEquiv_symm_app_objEquiv_symm, Equiv.apply_symm_apply]
  rw [ht, NatTrans.naturality_apply g]
  change (g.app U x : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E).app V
    (k, (SSet.stdSimplex.map (stdSimplex.objEquiv t)).app V (idS V)) = _
  congr 2
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]

lemma uncurry_curry {K X E : SSet.{u}} (G : K ⊗ X ⟶ E) : uncurryM (curryM G) = G := by
  ext U ⟨k, x⟩
  change G.app U (k, (SSet.yonedaEquiv.symm x).app U (idS U)) = G.app U (k, x)
  rw [yonedaEquiv_symm_app_objEquiv_symm, op_id, Functor.map_id_apply]

lemma uncurry_comp {K X X' E : SSet.{u}} (g : X ⟶ mapObj K E) (h : X' ⟶ X) :
    uncurryM (h ≫ g) = (K ◁ h) ≫ uncurryM g := by
  rw [← uncurry_curry ((K ◁ h) ≫ uncurryM g), ← curryM_comp, curry_uncurry]

/-- The exchange `K × (A × D) → A × (K × D)`. -/
def σx (K A D : SSet.{u}) : K ⊗ (A ⊗ D) ⟶ A ⊗ (K ⊗ D) := lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

lemma σx_σx (K A D : SSet.{u}) : σx K A D ≫ σx A K D = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [σx]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [σx]

lemma σx_natural (K A : SSet.{u}) {D D' : SSet.{u}} (h : D ⟶ D') :
    (K ◁ A ◁ h) ≫ σx K A D' = σx K A D ≫ (A ◁ K ◁ h) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [σx]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [σx]

/-- The exchange on maps. -/
noncomputable def swapMap {K A E D : SSet.{u}} (f : K ⊗ D ⟶ mapObj A E) : A ⊗ D ⟶ mapObj K E :=
  curryM (σx K A D ≫ uncurryM f)

lemma swapMap_swapMap {K A E D : SSet.{u}} (f : K ⊗ D ⟶ mapObj A E) : swapMap (swapMap f) = f := by
  unfold swapMap
  rw [uncurry_curry, ← Category.assoc, σx_σx, Category.id_comp, curry_uncurry]

lemma swapMap_natural {K A E D D' : SSet.{u}} (f : K ⊗ D' ⟶ mapObj A E) (h : D ⟶ D') :
    swapMap ((K ◁ h) ≫ f) = (A ◁ h) ≫ swapMap f := by
  unfold swapMap
  rw [uncurry_comp, ← Category.assoc, ← σx_natural, Category.assoc, ← curryM_comp]

/-- **The exchange isomorphism** `(E^A)^K ≅ (E^K)^A`. -/
noncomputable def swapIso (K A E : SSet.{u}) : mapObj K (mapObj A E) ≅ mapObj A (mapObj K E) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun f => swapMap (D := SSet.stdSimplex.obj U.unop) f
      invFun := fun g => swapMap (D := SSet.stdSimplex.obj U.unop) g
      left_inv := fun f => swapMap_swapMap f
      right_inv := fun g => swapMap_swapMap g }) (by
    intro U V θ
    ext f
    exact swapMap_natural f (SSet.stdSimplex.map θ.unop))

lemma swapIso_hom_app {K A E : SSet.{u}} {U : SimplexCategoryᵒᵖ} (f : (mapObj K (mapObj A E)).obj U) :
    (swapIso K A E).hom.app U f = swapMap (D := SSet.stdSimplex.obj U.unop) f := rfl

end PW

end StableAdams.SectionedFibrationClassification
