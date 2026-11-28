module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CounitCone
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Counit
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The counit contraction: the homotopy and the section as maps
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve CutChain

variable {B : Type u} [SmallCategory B] (Y : B ⥤ SSet.{u}) (b : B)

/-- The homotopy on a pair `(σ, β)` at a flag `t`. -/
noncomputable def hP {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) (t : ⦋n⦌ ⟶ ⦋1⦌) :
    (LB (proj Y) b) _⦋n⦌ :=
  hPγ Y b (σ : Simp Y n) (cone b (σ : Simp Y n).b β) t

lemma hP_map {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b)
    (t : ⦋n⦌ ⟶ ⦋1⦌) :
    (LB (proj Y) b).map θ.op (hP Y b σ β t) =
      hP Y b ((RN Y).map θ.op σ) (eqToHom (congrArg (fun x : ComposableArrows B m => x.obj (Fin.last m))
        (NatTrans.naturality_apply (proj Y) θ.op σ)) ≫
        ((proj Y).app _ σ).map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))) ≫ β) (θ ≫ t) :=
  hPγ_map Y b θ (σ : Simp Y n) _ t _ (cone_whisker Y b θ (σ : Simp Y n) β _ (eqToHom_comp_self _ _))

/-- The homotopy on a simplex of `L_B R_B Y (b)`. -/
noncomputable def hfun {n : ℕ} (s : (LB (proj Y) b) _⦋n⦌) (t : ⦋n⦌ ⟶ ⦋1⦌) : (LB (proj Y) b) _⦋n⦌ :=
  hP Y b ((pullback.fst (proj Y) (fgt b)).app _ s) (betaOf Y s) t

lemma hfun_key {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) (σ' : (RN Y) _⦋n⦌)
    (hσ : σ' = σ) (β' : ((proj Y).app _ σ').obj (Fin.last n) ⟶ b) (h : ofPair (proj Y) σ' β' = ofPair (proj Y) σ β)
    (t : ⦋n⦌ ⟶ ⦋1⦌) : hP Y b σ' β' t = hP Y b σ β t := by
  subst hσ
  have := ofPair_injective (proj Y) σ' h
  subst this
  rfl

lemma hfun_ofPair {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) (t : ⦋n⦌ ⟶ ⦋1⦌) :
    hfun Y b (ofPair (proj Y) σ β) t = hP Y b σ β t :=
  hfun_key Y b σ β _ (fst_ofPair (proj Y) σ β) _ (eq_ofPair_betaOf Y _).symm t

lemma hfun_map {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : (LB (proj Y) b) _⦋n⦌) (t : ⦋n⦌ ⟶ ⦋1⦌) :
    hfun Y b ((LB (proj Y) b).map θ.op s) (θ ≫ t) = (LB (proj Y) b).map θ.op (hfun Y b s t) := by
  rw [eq_ofPair_betaOf Y s]
  refine ((congrArg (fun z => hfun Y b z (θ ≫ t)) (map_ofPair (proj Y) θ _ _)).trans
    (hfun_ofPair Y b _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg _ (hfun_ofPair Y b _ _ t)).symm
  exact (hP_map Y b θ _ _ t).symm

/-- **The homotopy** `H : L_B R_B Y (b) × Δ[1] → L_B R_B Y (b)`. -/
noncomputable def homotC : LB (proj Y) b ⊗ Δ[1] ⟶ LB (proj Y) b where
  app U := ↾fun p => hfun Y b (n := U.unop.len) p.1 (stdSimplex.objEquiv p.2)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨⟨n⟩⟩ := U
    obtain ⟨⟨m⟩⟩ := V
    exact hfun_map Y b θ.unop p.1 (stdSimplex.objEquiv p.2)

lemma homotC_app {n : ℕ} (s : (LB (proj Y) b) _⦋n⦌) (τ : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (homotC Y b).app _ (s, τ) = hfun Y b s (stdSimplex.objEquiv τ) := rfl

lemma eqToHom_eqToHom_id {X : B} (e₁ e₂ : X = X) (f : X ⟶ X) (hf : f = 𝟙 X) :
    𝟙 X = eqToHom e₁ ≫ eqToHom e₂ ≫ f ≫ 𝟙 X := by
  subst hf
  simp

/-- The section on simplices: the constant string at `b`, terminal arrow `1_b`. -/
noncomputable abbrev secFun {n : ℕ} (y : (Y.obj b) _⦋n⦌) : (LB (proj Y) b) _⦋n⦌ :=
  ofPair (proj Y) (fiberSimp Y b y : RN Y _⦋n⦌) (𝟙 b)

lemma secFun_map {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (y : (Y.obj b) _⦋n⦌) :
    secFun Y b ((Y.obj b).map θ.op y) = (LB (proj Y) b).map θ.op (secFun Y b y) := by
  have h : (fiberSimp Y b ((Y.obj b).map θ.op y) : RN Y _⦋m⦌) = (RN Y).map θ.op (fiberSimp Y b y : RN Y _⦋n⦌) :=
    NatTrans.naturality_apply (fiberIncl Y b) θ.op y
  refine Eq.trans ?_ (map_ofPair (proj Y) θ _ _).symm
  refine ofPair_eq_of Y b h _ _ ?_
  exact eqToHom_eqToHom_id _ _ _ (Functor.const_obj_map _ _ _)

/-- **The section** `s_b : Y(b) → L_B R_B Y (b)`. -/
noncomputable def secC : Y.obj b ⟶ LB (proj Y) b where
  app U := ↾fun y => secFun Y b (n := U.unop.len) y
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨⟨n⟩⟩ := U
    obtain ⟨⟨m⟩⟩ := V
    exact secFun_map Y b θ.unop y

end CommaRect

end StableAdams.SectionedFibrationClassification
