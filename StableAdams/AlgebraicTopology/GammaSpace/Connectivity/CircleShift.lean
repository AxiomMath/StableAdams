module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shifting a Γ-space by a circle coordinate, and the bisimplicial form of `∇(B)ₙ₊₁`

For a Γ-space `B` and a simplicial degree `a`, `B⟨a⟩ = B(S¹ₐ ∧ -)` is again a Γ-space (actual
reducedness: `S¹ₐ ∧ 𝟎 = 𝟎`), and the circle operators give Γ-maps `B⟨a⟩ → B⟨a'⟩`.

* `smashLeftFun X`, `smashLeftNat f`: `Y ↦ X ∧ Y` and `f ∧ -`;
* `gammaShift B a`, `gammaShiftMap B θ`;
* `nablaBis B n : SimplicialObject PtSSet`, `a ↦ ∇(B⟨a⟩)ₙ` (outer index `a`);
* `nablaBis_diag_map`: the diagonal operators of `nablaBis B n` are the operators of the actual
  level `∇(B)ₙ₊₁` (`Sⁿ⁺¹ = S¹ ∧ Sⁿ` degreewise);
* `nablaBis_zero_subsingleton`: in outer degree `0` every simplex is the basepoint.
-/

noncomputable section

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt

theorem smashHom_id' (X Y : FinPt) : smashHom (𝟙 X) (𝟙 Y) = 𝟙 (smashObj X Y) := smash.map_id (X, Y)

theorem smashHom_comp' {X Y X' Y' X'' Y'' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'')
    (g' : Y' ⟶ Y'') : smashHom (f ≫ f') (g ≫ g') = smashHom f g ≫ smashHom f' g' :=
  smash.map_comp (X := (X, Y)) (Y := (X', Y')) (Z := (X'', Y'')) (f, g) (f', g')

theorem smashHom_swap {X Y X' Y' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y') :
    smashHom (𝟙 X) g ≫ smashHom f (𝟙 Y') = smashHom f (𝟙 Y) ≫ smashHom (𝟙 X') g := by
  rw [← smashHom_comp', ← smashHom_comp', Category.id_comp, Category.comp_id, Category.id_comp,
    Category.comp_id]

/-- `Y ↦ X ∧ Y`. -/
@[simps]
def smashLeftFun (X : FinPt) : FinPt ⥤ FinPt where
  obj Y := smashObj X Y
  map g := smashHom (𝟙 X) g
  map_id Y := smashHom_id' X Y
  map_comp f g := by
    rw [← smashHom_comp', Category.id_comp]

/-- `f ∧ - : (X ∧ -) ⟶ (X' ∧ -)`. -/
@[simps]
def smashLeftNat {X X' : FinPt} (f : X ⟶ X') : smashLeftFun X ⟶ smashLeftFun X' where
  app Y := smashHom f (𝟙 Y)
  naturality _ _ g := smashHom_swap f g

/-- **The shifted Γ-space** `B⟨a⟩ = B(S¹ₐ ∧ -)`. -/
def gammaShift (B : GammaSpace.{u}) (a : SimplexCategoryᵒᵖ) : GammaSpace.{u} :=
  ⟨smashLeftFun (circle.obj a) ⋙ B.obj, fun K => B.property K⟩

/-- The Γ-map `B⟨a⟩ → B⟨a'⟩` induced by a circle operator. -/
def gammaShiftMap (B : GammaSpace.{u}) {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') :
    gammaShift B a ⟶ gammaShift B a' :=
  ObjectProperty.homMk (Functor.whiskerRight (smashLeftNat (circle.map θ)) B.obj)

/-- **`a ↦ ∇(B⟨a⟩)ₙ`**, a simplicial pointed simplicial set. -/
def nablaBis (B : GammaSpace.{u}) (n : ℕ) : SimplicialObject PtSSet.{u} where
  obj a := (gammaShift B a).nablaLevel n
  map θ := GammaSpace.nablaLevelMap (gammaShiftMap B θ) n
  map_id a := by
    refine NatTrans.ext (funext fun K => ?_)
    change (B.obj.map (smashHom (circle.map (𝟙 a)) (𝟙 _))).app K = 𝟙 _
    rw [circle.map_id, smashHom_id', B.obj.map_id]
    rfl
  map_comp θ ψ := by
    refine NatTrans.ext (funext fun K => ?_)
    change (B.obj.map (smashHom (circle.map (θ ≫ ψ)) (𝟙 _))).app K =
      (B.obj.map (smashHom (circle.map θ) (𝟙 _))).app K ≫ (B.obj.map (smashHom (circle.map ψ) (𝟙 _))).app K
    rw [← NatTrans.comp_app, ← B.obj.map_comp, ← smashHom_comp', circle.map_comp, Category.id_comp]

theorem nablaBis_obj_obj (B : GammaSpace.{u}) (n : ℕ) (a K : SimplexCategoryᵒᵖ) :
    ((nablaBis B n).obj a).obj K = (B.obj.obj (smashObj (circle.obj a) ((sphere n).obj K))).obj K := rfl

theorem nablaBis_diag_map (B : GammaSpace.{u}) (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    ((nablaBis B n).map θ).app K ≫ ((nablaBis B n).obj L).map θ = (B.nablaLevel (n + 1)).map θ := by
  change (B.obj.map (smashHom (circle.map θ) (𝟙 _))).app K ≫
      ((B.obj.map (smashHom (𝟙 (circle.obj L)) ((sphere n).map θ))).app K ≫
        (B.obj.obj (smashObj (circle.obj L) ((sphere n).obj L))).map θ) =
    (B.obj.map ((sphere (n + 1)).map θ)).app K ≫ (B.obj.obj ((sphere (n + 1)).obj L)).map θ
  rw [← Category.assoc, ← NatTrans.comp_app, ← B.obj.map_comp, ← smashHom_comp', Category.comp_id,
    Category.id_comp]
  rfl

/-- **In outer degree `0` the shifted levels are points.** -/
theorem nablaBis_zero_subsingleton (B : GammaSpace.{u}) (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    Subsingleton (((nablaBis B n).obj (op ⦋0⦌)).obj K) := by
  rw [nablaBis_obj_obj]
  have h : smashObj (circle.obj (op ⦋0⦌)) ((sphere n).obj K) = FinPt.of 0 :=
    FinPt.eq_of_n_eq_zero (by change 0 * _ = 0; exact Nat.zero_mul _)
  rw [h]
  exact B.property K

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
