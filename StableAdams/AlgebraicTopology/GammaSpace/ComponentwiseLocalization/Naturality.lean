module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Naturality of the componentwise localization

Generic and strict, **in rank-preserving maps of Γ-spaces**: for `φ : A ⟶ B` with `φ ≫ r_B = r_A`,
the fibre maps `fibHom` (functorial: `fibHom_id`, `fibHom_comp`) and the induced
**`locHom φ : A_L ⟶ B_L`**, over `Γ(M)` (`locHom_rank`).
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

variable {M : Type u} [AddCommMonoid M] (L : SSet.{u} ⥤ SSet.{u})

section Hom

variable {A B C : GammaSpace.{u}} {rA : A ⟶ gammaSpace M} {rB : B ⟶ gammaSpace M} {rC : C ⟶ gammaSpace M}

lemma rk_hom (φ : A ⟶ B) (hφ : φ ≫ rB = rA) {X : FinPt} {K : SimplexCategoryᵒᵖ} (σ : (A.obj.obj X).obj K) :
    rk rB (((φ.hom.app X).app K).toFun σ) = rk rA σ :=
  congrArg (fun ψ => ((ψ.hom.app X).app K).toFun σ) hφ

/-- The map of rank-`v` fibres induced by a rank-preserving map. -/
def fibHom (φ : A ⟶ B) (hφ : φ ≫ rB = rA) (X : FinPt) (v : Vec M X) : fib rA X v ⟶ fib rB X v where
  app K := ↾fun σ => ⟨((φ.hom.app X).app K).toFun σ.1, (rk_hom φ hφ σ.1).trans σ.2⟩
  naturality K K' θ := by
    ext σ
    exact Subtype.ext (congrArg (fun ψ => Pointed.Hom.toFun ψ σ.1) ((φ.hom.app X).naturality θ))

lemma fibHom_id (X : FinPt) (v : Vec M X) : fibHom (𝟙 A) (Category.id_comp rA) X v = 𝟙 _ := rfl

lemma fibHom_comp (φ : A ⟶ B) (ψ : B ⟶ C) (hφ : φ ≫ rB = rA) (hψ : ψ ≫ rC = rB) (X : FinPt) (v : Vec M X) :
    fibHom (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ]) X v = fibHom φ hφ X v ≫ fibHom ψ hψ X v := rfl

lemma fibHom_fibMap (φ : A ⟶ B) (hφ : φ ≫ rB = rA) {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w : Vec M Y)
    (h : push f v = w) : fibHom φ hφ X v ≫ fibMap rB f v w h = fibMap rA f v w h ≫ fibHom φ hφ Y w := by
  ext K σ
  exact Subtype.ext (congrArg (fun ψ => Pointed.Hom.toFun (ψ.app K) σ.1) (φ.hom.naturality f)).symm

/-- `locHom` on simplices. -/
def eltHom (φ : A ⟶ B) (hφ : φ ≫ rB = rA) {X : FinPt} {K : SimplexCategoryᵒᵖ} (e : Elt rA L X K) : Elt rB L X K :=
  match e with
  | Option.none => Option.none
  | Option.some ⟨v, τ⟩ => Option.some ⟨v, (L.map (fibHom φ hφ X v.1)).app K τ⟩

/-- **The map of componentwise localizations induced by a rank-preserving map.** -/
def locHom (φ : A ⟶ B) (hφ : φ ≫ rB = rA) : loc rA L ⟶ loc rB L where
  hom :=
    { app X :=
        { app K := ⟨eltHom L φ hφ, rfl⟩
          naturality K K' θ := by
            refine Pointed.Hom.ext (funext fun e => ?_)
            rcases e with _ | ⟨v, τ⟩
            · rfl
            · change (some ⟨v, (L.map (fibHom φ hφ X v.1)).app K' ((L.obj (fib rA X v.1)).map θ τ)⟩ :
                  Elt rB L X K') = some ⟨v, (L.obj (fib rB X v.1)).map θ ((L.map (fibHom φ hφ X v.1)).app K τ)⟩
              rw [NatTrans.naturality_apply] }
      naturality X Y f := by
        refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
        rcases e with _ | ⟨v, τ⟩
        · rfl
        · change eltHom L φ hφ (eltAct rA L f K (some ⟨v, τ⟩)) =
            eltAct rB L f K (some ⟨v, (L.map (fibHom φ hφ X v.1)).app K τ⟩)
          by_cases h : push f v.1 = zv Y
          · rw [eltAct_some_of_eq rA L f v τ h, eltAct_some_of_eq rB L f v _ h]
            rfl
          · rw [eltAct_some_of_ne rA L f v τ _ rfl h, eltAct_some_of_ne rB L f v _ _ rfl h]
            change (some ⟨⟨push f v.1, h⟩, (L.map (fibHom φ hφ Y (push f v.1))).app K
                ((L.map (fibMap rA f v.1 _ rfl)).app K τ)⟩ : Elt rB L Y K) =
              some ⟨⟨push f v.1, h⟩, (L.map (fibMap rB f v.1 _ rfl)).app K ((L.map (fibHom φ hφ X v.1)).app K τ)⟩
            rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← L.map_comp, ← L.map_comp,
              fibHom_fibMap] }

/-- `locHom` lies over `Γ(M)`. -/
theorem locHom_rank (φ : A ⟶ B) (hφ : φ ≫ rB = rA) : locHom L φ hφ ≫ locRank rB L = locRank rA L := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => NatTrans.ext (funext fun K =>
    Pointed.Hom.ext (funext fun e => ?_))))
  rcases e with _ | ⟨v, τ⟩ <;> rfl

variable {L} (η : 𝟭 SSet.{u} ⟶ L)

end Hom

end StableAdams.AlgebraicPermutativeCategories.RankLocal
