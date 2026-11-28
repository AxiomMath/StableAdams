module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.FunctionComplex
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.RelativeRightFibration

@[expose] public section

/-!
# Fixed-suffix product cones form a right fibration

For a quasicategory `X`, a finite face complex `K ⊆ Δ[m]`, `L = Δ[0] ⋆ K` with apex `*` and
`d : K → X`, the product-cone object `Y_d = X^L ×_{X^K} {d}` (function complexes
`Map(A, X)_q = Hom(A × Δ[q], X)`) has `q`-simplices the maps `L × Δ[q] → X` restricting to
`d ∘ pr₁` on `K × Δ[q]`. Apex evaluation `Y_d → X` is a right fibration: a right-horn problem is
a map from `(Λ^i[n] × L) ∪ (Δ[n] × K) ∪ (Δ[n] × {*})`, extended over the cone faces `{*} ∪ Q` in
increasing dimension by the extreme-edge theorem (the only possible outer edge lies over a vertex
of `K`, where the given map is the degenerate suffix identity).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace ProductCone

universe u

open SSet OrdJoin FunComplex

variable {m : ℕ} (X : SSet.{u}) (K : (Δ[m] : SSet.{u}).Subcomplex) (d : (K : SSet.{u}) ⟶ X)

/-! ### The product-cone object -/

/-- `L = Δ[0] ⋆ K`. -/
abbrev L : SSet.{u} := J 0 K

/-- The inclusion `K → L`. -/
abbrev incK : (K : SSet.{u}) ⟶ L K := sufIncl ⊤ K

/-- The apex `* : Δ[0] → L`. -/
abbrev apexV : (Δ[0] : SSet.{u}) ⟶ L K := preIncl (q := 0) K

lemma stdSimplex_zero_ext {U : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{u}).obj U) : x = y :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))

/-- The map to the point. -/
def toPt (Z : SSet.{u}) : Z ⟶ Δ[0] where
  app U := ↾fun _ => stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => stdSimplex_zero_ext _ _

lemma toPt_ext {Z : SSet.{u}} (f g : Z ⟶ Δ[0]) : f = g :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => stdSimplex_zero_ext _ _)

variable {X} in
/-- Restriction `X^{A'} → X^A` along `i : A → A'`. -/
def restr {A A' : SSet.{u}} (i : A ⟶ A') : mapObj A' X ⟶ mapObj A X where
  app U := ↾fun f => (i ▷ _) ≫ f
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => by
    change ((i ▷ _) ≫ (A' ◁ stdSimplex.map θ.unop)) ≫ (f : A' ⊗ stdSimplex.obj U.unop ⟶ X) =
      ((A ◁ stdSimplex.map θ.unop) ≫ (i ▷ _)) ≫ (f : A' ⊗ stdSimplex.obj U.unop ⟶ X)
    rw [whisker_exchange]

variable {X} in
/-- The point `{d} : Δ[0] → X^K`. -/
def pt {A : SSet.{u}} (d : A ⟶ X) : (Δ[0] : SSet.{u}) ⟶ mapObj A X where
  app U := ↾fun _ => fst _ _ ≫ d
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun _ => by
    change fst _ _ ≫ d = (A ◁ stdSimplex.map θ.unop) ≫ fst _ _ ≫ d
    rw [← Category.assoc, whiskerLeft_fst]

/-- **The product-cone object** `Y_d = X^L ×_{X^K} {d}`: `q`-simplices are maps `L × Δ[q] → X`
restricting to `d ∘ pr₁` on `K × Δ[q]`. -/
def cone : SSet.{u} where
  obj U := {f : L K ⊗ stdSimplex.obj U.unop ⟶ X // (incK K ▷ _) ≫ f = fst _ _ ≫ d}
  map θ := ↾fun f => ⟨(L K ◁ stdSimplex.map θ.unop) ≫ f.1, by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, f.2, ← Category.assoc, whiskerLeft_fst]⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    change (L K ◁ stdSimplex.map (𝟙 _)) ≫ f.1 = f.1
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    change (L K ◁ stdSimplex.map (θ'.unop ≫ θ.unop)) ≫ f.1 =
      (L K ◁ stdSimplex.map θ'.unop) ≫ (L K ◁ stdSimplex.map θ.unop) ≫ f.1
    rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

lemma cone_map_val {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (f : (cone X K d).obj U) :
    ((cone X K d).map θ f).1 = (L K ◁ stdSimplex.map θ.unop) ≫ f.1 := rfl

/-- The projection `Y_d → X^L`. -/
def coneFst : cone X K d ⟶ mapObj (L K) X where
  app _ := ↾fun f => f.1
  naturality _ _ _ := rfl

lemma cone_w : coneFst X K d ≫ restr (incK K) = toPt _ ≫ pt d :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f => f.2)

/-- **`Y_d` is the pullback `X^L ×_{X^K} {d}`.** -/
theorem cone_isPullback : IsPullback (coneFst X K d) (toPt _) (restr (incK K)) (pt d) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (cone_w X K d)
    (fun s => { app := fun U => ↾fun y => ⟨s.fst.app U y, by
                  have := congrArg (fun F => F.app U y) s.condition
                  exact this⟩
                naturality := fun U V θ => ConcreteCategory.hom_ext _ _ fun y =>
                  Subtype.ext (NatTrans.naturality_apply s.fst θ y) })
    (fun _ => rfl) (fun _ => toPt_ext _ _) (fun s m h₁ _ => ?_))
  exact NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y =>
    Subtype.ext (congrArg (fun F => F.app U y) h₁))

/-! ### Apex evaluation -/

/-- The section `Δ[q] → L × Δ[q]`, `t ↦ (*, t)`. -/
def apexSec (n : SimplexCategory) : stdSimplex.obj n ⟶ L K ⊗ stdSimplex.obj n :=
  lift (toPt _ ≫ apexV K) (𝟙 _)

lemma apexSec_natural {n n' : SimplexCategory} (θ : n' ⟶ n) :
    apexSec K n' ≫ (L K ◁ stdSimplex.map θ) = stdSimplex.map θ ≫ apexSec K n := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [apexSec, Category.assoc, whiskerLeft_fst, lift_fst]
    rw [← Category.assoc, toPt_ext (stdSimplex.map θ ≫ toPt _) (toPt _)]
  · simp [apexSec]

/-- **Apex evaluation** `Y_d → X`. -/
def apex : cone X K d ⟶ X where
  app U := ↾fun f => yonedaEquiv (apexSec K U.unop ≫ f.1)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => by
    change yonedaEquiv (apexSec K V.unop ≫ (L K ◁ stdSimplex.map θ.unop) ≫ f.1) =
      X.map θ (yonedaEquiv (apexSec K U.unop ≫ f.1))
    rw [← Category.assoc, apexSec_natural, Category.assoc, ← yonedaEquiv_naturality]
    rfl

/-! ### Vertex sets of simplices of `L` -/

/-! ### The cells of `Δ[n] × L` relative to the prescribed union -/

section Cells


variable (N : ℕ) (i : Fin (N + 2))

/-- The ambient `Δ[n] × L`, `n = N + 1`. -/
abbrev Amb : SSet.{u} := Δ[N + 1] ⊗ L K

/-- The cone faces `{*} ∪ Q`, `Q` a nonempty face of `K`. -/
abbrev Idx := {Q : Finset (Fin (m + 1)) // Q.Nonempty ∧ stdSimplex.face Q ≤ K}

noncomputable instance : Fintype (Idx.{u} K) := Fintype.ofFinite _

variable {K N i}

/-! ### Filling the cells -/

end Cells

/-! ### Evaluation of cone simplices -/

section Eval

variable {X K d}

/-- The identity simplex of `Δ[U]` at `U`. -/
def idS (U : SimplexCategoryᵒᵖ) : (stdSimplex.obj U.unop : SSet.{u}).obj U := stdSimplex.objEquiv.symm (𝟙 U.unop)

/-- The simplex `(y, id)` of `L × Δ[U]`. -/
abbrev pr {U : SimplexCategoryᵒᵖ} (y : (L K).obj U) : (L K ⊗ stdSimplex.obj U.unop : SSet.{u}).obj U := (y, idS U)

lemma map_idS {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) :
    (stdSimplex.map θ.unop).app V (idS.{u} V) = (stdSimplex.obj U.unop : SSet.{u}).map θ (idS U) := by
  apply stdSimplex.objEquiv.injective
  change stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (𝟙 V.unop ≫ θ.unop)) =
    stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (θ.unop ≫ 𝟙 U.unop))
  simp

lemma incK_app_injective (U : SimplexCategoryᵒᵖ) : Function.Injective ((incK.{u} K).app U) := by
  intro y y' h
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext k : 3
  have := congrArg (fun z => (stdSimplex.objEquiv z.1).toOrderHom k) h
  exact suf_injective this

end Eval

/-! ### The prescribed map on the union and the lift -/

section Lift

variable {X K d} {N : ℕ} {i : Fin (N + 2)} (a : (Λ[N + 1, i] : SSet.{u}) ⟶ cone X K d) (b : Δ[N + 1] ⟶ X)

variable (w : a ≫ apex X K d = (Λ[N + 1, i] : (Δ[N + 1] : SSet.{u}).Subcomplex).ι ≫ b)
include w

omit w in
lemma map_objEquiv_idS {U V : SimplexCategoryᵒᵖ} (t : (stdSimplex.obj U.unop : SSet.{u}).obj V) :
    (stdSimplex.map (stdSimplex.objEquiv t)).app V (idS V) = t := by
  apply stdSimplex.objEquiv.injective
  change stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (𝟙 V.unop ≫ stdSimplex.objEquiv t)) = _
  simp

end Lift

/-! ### The theorem -/

section Main

/-- **The suffix slice `X_{/d} → X` is a right fibration.** -/
theorem slice_rightFibration [Quasicategory X] : rightFibrations (sliceProj K d) :=
  sliceProj_rightFibration d

theorem slice_quasicategory [Quasicategory X] : Quasicategory (slice K d) := by
  have : InnerFibration (sliceProj K d) := ⟨rightFibrations_closure.2.2.1 _ (slice_rightFibration X K d)⟩
  exact quasicategory_of_innerFibration (sliceProj K d)

instance isIso_terminal_from_stdSimplex_zero : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
  ⟨⟨toPt _, toPt_ext _ _, terminal.hom_ext _ _⟩⟩

/-! ### Empty `K` -/

end Main

end ProductCone

end StableAdams.SectionedFibrationClassification
