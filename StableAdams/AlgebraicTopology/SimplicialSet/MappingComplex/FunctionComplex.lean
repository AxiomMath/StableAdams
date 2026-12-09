module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Simplicial function complexes and mapping path objects

`Map(A, B)_q = Hom(A × Δ[q], B)` with operators by precomposition in the second factor;
`B^I = Map(Δ[1], B)` with endpoint evaluations `e₀, e₁ : B^I → B`; for `λ : A → B` the mapping
path object `E_λ = A ×_{B, e₁} B^I` (degreewise pullback) with `p (a, h) = a`, `q (a, h) = h(0)` and
`s a = (a, const_{λ a})`. The coordinate `h` runs from `q(a, h)` at `0` to `λ a` at `1`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite

namespace StableAdams.SectionedFibrationClassification

namespace FunComplex

universe u

open SSet

/-- **The function complex** `Map(A, B)_q = Hom(A × Δ[q], B)`. -/
def mapObj (A B : SSet.{u}) : SSet.{u} where
  obj U := (A ⊗ stdSimplex.obj U.unop) ⟶ B
  map θ := ↾fun f => (A ◁ stdSimplex.map θ.unop) ≫ f
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    change (A ◁ stdSimplex.map (𝟙 _)) ≫ f = f
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    change (A ◁ stdSimplex.map (θ'.unop ≫ θ.unop)) ≫ f = (A ◁ stdSimplex.map θ'.unop) ≫ (A ◁ stdSimplex.map θ.unop) ≫ f
    rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

lemma mapObj_map {A B : SSet.{u}} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (f : (mapObj A B).obj U) :
    (mapObj A B).map θ f = (A ◁ stdSimplex.map θ.unop) ≫ f := rfl

/-- The path object `B^I = Map(Δ[1], B)`. -/
abbrev pathObj (B : SSet.{u}) : SSet.{u} := mapObj Δ[1] B

/-- The point `(i, x)` of `Δ[1] × Δ[q]`. -/
def vertexSection (i : Fin 2) (n : SimplexCategory) : stdSimplex.obj n ⟶ Δ[1] ⊗ stdSimplex.obj n :=
  lift (stdSimplex.map (SimplexCategory.const _ _ i)) (𝟙 _)

lemma vertexSection_natural (i : Fin 2) {n n' : SimplexCategory} (θ : n' ⟶ n) :
    vertexSection i n' ≫ (Δ[1] ◁ stdSimplex.map θ) = stdSimplex.map θ ≫ vertexSection i n := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [vertexSection, Category.assoc, whiskerLeft_fst, lift_fst]
    rw [← Functor.map_comp]
    congr 1
  · simp [vertexSection]

/-- **Endpoint evaluation** `eᵢ : B^I → B`. -/
def eval (B : SSet.{u}) (i : Fin 2) : pathObj B ⟶ B where
  app U := ↾fun h => yonedaEquiv (vertexSection i U.unop ≫ h)
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    let h' : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ B := h
    change yonedaEquiv (vertexSection i V.unop ≫ (Δ[1] ◁ stdSimplex.map θ.unop) ≫ h') =
      B.map θ (yonedaEquiv (vertexSection i U.unop ≫ h'))
    rw [← Category.assoc, vertexSection_natural, Category.assoc]
    exact (yonedaEquiv_naturality θ.unop _).symm

lemma eval_app (B : SSet.{u}) (i : Fin 2) {U : SimplexCategoryᵒᵖ} (h : (pathObj B).obj U) :
    (eval B i).app U h = yonedaEquiv (vertexSection i U.unop ≫ h) := rfl

/-- The constant path at a simplex `x`. -/
def constPath {B : SSet.{u}} {U : SimplexCategoryᵒᵖ} (x : B.obj U) : (pathObj B).obj U :=
  snd _ _ ≫ yonedaEquiv.symm x

lemma eval_constPath {B : SSet.{u}} (i : Fin 2) {U : SimplexCategoryᵒᵖ} (x : B.obj U) :
    (eval B i).app U (constPath x) = x := by
  rw [eval_app, constPath, ← Category.assoc, vertexSection, lift_snd, Category.id_comp,
    Equiv.apply_symm_apply]

lemma constPath_natural {B : SSet.{u}} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : B.obj U) :
    (pathObj B).map θ (constPath x) = constPath (B.map θ x) := by
  rw [mapObj_map, constPath, constPath, ← Category.assoc, whiskerLeft_snd, Category.assoc,
    yonedaEquiv_symm_naturality_left]
  rfl

/-! ### The mapping path object -/

variable {A B : SSet.{u}} (l : A ⟶ B)

/-- **The mapping path object** `E_λ = A ×_{B, e₁} B^I`, degreewise. -/
def mapPath : SSet.{u} where
  obj U := {x : A.obj U × (pathObj B).obj U // (eval B 1).app U x.2 = l.app U x.1}
  map θ := ↾fun x => ⟨(A.map θ x.1.1, (pathObj B).map θ x.1.2), by
    rw [NatTrans.naturality_apply, x.2, ← NatTrans.naturality_apply]⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun f => f x.1.1) (A.map_id U)
    · exact congrArg (fun f => f x.1.2) ((pathObj B).map_id U)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun f => f x.1.1) (A.map_comp θ θ')
    · exact congrArg (fun f => f x.1.2) ((pathObj B).map_comp θ θ')

/-- `p(a, h) = a`. -/
def mapPathP : mapPath l ⟶ A where
  app _ := ↾fun x => x.1.1
  naturality _ _ _ := rfl

/-- The path coordinate `(a, h) ↦ h`. -/
def mapPathH : mapPath l ⟶ pathObj B where
  app _ := ↾fun x => x.1.2
  naturality _ _ _ := rfl

/-- `q(a, h) = h(0)`. -/
def mapPathQ : mapPath l ⟶ B := mapPathH l ≫ eval B 0

/-- `s(a) = (a, const_{λ a})`. -/
def mapPathS : A ⟶ mapPath l where
  app U := ↾fun a => ⟨(a, constPath (l.app U a)), eval_constPath 1 _⟩
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change constPath (l.app V (A.map θ a)) = (pathObj B).map θ (constPath (l.app U a))
    rw [constPath_natural, NatTrans.naturality_apply]

lemma mapPath_w : mapPathH l ≫ eval B 1 = mapPathP l ≫ l := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => x.2)

/-- The map into `E_λ` from a compatible pair. -/
def mapPathLift {X : SSet.{u}} (f : X ⟶ pathObj B) (g : X ⟶ A) (w : f ≫ eval B 1 = g ≫ l) : X ⟶ mapPath l where
  app U := ↾fun y => ⟨(g.app U y, f.app U y), congrArg (fun F => F.app U y) w⟩
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact NatTrans.naturality_apply g θ y
    · exact NatTrans.naturality_apply f θ y

/-- `E_λ` is the pullback `A ×_{B, e₁} B^I`. -/
theorem mapPath_isPullback : IsPullback (mapPathH l) (mapPathP l) (eval B 1) l := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (mapPath_w l)
    (fun s => mapPathLift l s.fst s.snd s.condition)
    (fun _ => rfl) (fun _ => rfl) (fun s m h₁ h₂ => ?_))
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (Prod.ext ?_ ?_))
  · exact congrArg (fun F => F.app U y) h₂
  · exact congrArg (fun F => F.app U y) h₁

lemma mapPathS_P : mapPathS l ≫ mapPathP l = 𝟙 A := rfl

lemma mapPathS_Q : mapPathS l ≫ mapPathQ l = l := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => ?_)
  exact eval_constPath 0 _

end FunComplex

end StableAdams.SectionedFibrationClassification
