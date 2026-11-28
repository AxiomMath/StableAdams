module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.Hom
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Barratt–Eccles operator category

The operators of `𝒟` in simplicial degree `q` are `DHom q X Y`, with composition `DHom.comp`.

* `discHom X Y`: the discrete simplicial set on the based maps `X ⟶ Y`, the hom object of `ℱ`. The
  forgetful map `ξ : 𝒟(m, n) → ℱ(m, n)`, `f ↦ f.α`, is compatible with composition and identities
  (`xi_comp`, `xi_id`).
* `IsPi`: based maps whose nonzero fibers have at most one element; `piLift` embeds them with the
  unique (unit) operations of arities `0` and `1`, functorially (`piLift_comp`, `piLift_id`),
  with `ξ ∘ piLift = id` (`piLift_α`).
* The operators out of `𝟎` and into `𝟎` are unique in every simplicial degree (`Unique` instances).
* `EDiagram`: enriched diagrams `𝒟 → sSet_*`; reduced ones (`EDiagram.IsReduced`) send `𝟎` to the
  point.
* `ofGamma B`: the restriction of a Γ-space `B` along `ξ`, a reduced enriched diagram
  (`isReduced_ofGamma`).
-/

open CategoryTheory Opposite Simplicial Equiv Limits

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp

open FinPt RelativeCategoryHammocks

variable {X Y Z : FinPt}

/-! ### The forgetful functor `ξ : 𝒟 → ℱ` -/

/-- The discrete simplicial set on the based maps `X → Y`. -/
abbrev discHom (X Y : FinPt) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y)

lemma xi_comp {q : ℕ} (f : DHom q X Y) (g : DHom q Y Z) : (f.comp g).α = f.α ≫ g.α := rfl

lemma xi_id (q : ℕ) (X : FinPt) : (DHom.id q X).α = 𝟙 X := rfl

/-! ### The subcategory `Π` -/

/-- `α ∈ Π`: every nonzero fiber has at most one element. -/
def IsPi (α : X ⟶ Y) : Prop := ∀ j : Fin Y.n, r α j ≤ 1

lemma isPi_iff (α : X ⟶ Y) :
    IsPi α ↔ ∀ j : Fin Y.n, Fintype.card {i : X.Elt // α.toFun i = j.succ} ≤ 1 := by
  simp only [IsPi, r_eq_card]

lemma isPi_iff_injOn (α : X ⟶ Y) :
    IsPi α ↔ ∀ x y, α.toFun x = α.toFun y → α.toFun x ≠ 0 → x = y := by
  rw [isPi_iff]
  constructor
  · intro h x y hxy hx
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hx
    have := Fintype.card_le_one_iff.1 (h j) ⟨x, hj.symm⟩ ⟨y, hxy ▸ hj.symm⟩
    exact congrArg Subtype.val this
  · intro h j
    refine Fintype.card_le_one_iff.2 fun a b => Subtype.ext ?_
    exact h _ _ (a.2.trans b.2.symm) (by rw [a.2]; exact Fin.succ_ne_zero j)

lemma isPi_id (X : FinPt) : IsPi (𝟙 X) :=
  (isPi_iff_injOn _).2 fun _ _ h _ => h

lemma isPi_comp {α : X ⟶ Y} {β : Y ⟶ Z} (hα : IsPi α) (hβ : IsPi β) : IsPi (α ≫ β) := by
  rw [isPi_iff_injOn] at hα hβ ⊢
  intro x y hxy hx
  simp only [comp_toFun, Function.comp_apply] at hxy hx
  have h1 := hβ _ _ hxy hx
  refine hα _ _ h1 fun h0 => hx ?_
  rw [h0, β.map_zero]

lemma isPi_proj (n : ℕ) (i : Fin n) : IsPi (FinPt.proj n i) := by
  rw [isPi_iff_injOn]
  intro x y hxy hx
  simp only [FinPt.proj] at hxy hx
  split_ifs at hxy hx with h1 h2 h2
  · rw [h1, h2]
  · exact absurd hxy (by decide)
  · exact absurd rfl hx
  · exact absurd rfl hx

theorem subsingleton_perm_of_le_one {r : ℕ} (h : r ≤ 1) : Subsingleton (Perm (Fin r)) :=
  ⟨fun σ τ => Equiv.ext fun a => (Fin.subsingleton_iff_le_one.2 h).elim _ _⟩

/-- The embedding of `Π` into `𝒟`: the unique operations of arities `0` and `1`. -/
def piLift (q : ℕ) (α : X ⟶ Y) : DHom q X Y := ⟨α, fun _ _ => 1⟩

lemma piLift_α (q : ℕ) (α : X ⟶ Y) : (piLift q α).α = α := rfl

lemma eq_piLift {q : ℕ} {α : X ⟶ Y} (hα : IsPi α) (f : DHom q X Y) (hf : f.α = α) :
    f = piLift q α := by
  obtain ⟨β, x⟩ := f
  subst hf
  congr
  funext j t
  haveI := subsingleton_perm_of_le_one (hα j)
  exact Subsingleton.elim _ _

lemma piLift_comp {q : ℕ} {α : X ⟶ Y} {β : Y ⟶ Z} (hα : IsPi α) (hβ : IsPi β) :
    (piLift q α).comp (piLift q β) = piLift q (α ≫ β) :=
  eq_piLift (isPi_comp hα hβ) _ rfl

lemma piLift_id (q : ℕ) (X : FinPt) : piLift q (𝟙 X) = DHom.id q X := rfl

lemma piLift_map {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (α : X ⟶ Y) : (piLift q α).map θ = piLift q' α :=
  rfl

/-! ### The zero objects -/

instance (q : ℕ) (Y : FinPt) : Unique (DHom q (FinPt.of 0) Y) where
  default := ⟨FinPt.fromZero Y, fun _ _ => 1⟩
  uniq f := by
    refine (eq_piLift ?_ f (FinPt.hom_zero_ext _ _)).trans rfl
    rw [isPi_iff_injOn]
    intro x y _ _
    exact Subsingleton.elim _ _

instance (q : ℕ) (X : FinPt) : Unique (DHom q X (FinPt.of 0)) where
  default := ⟨FinPt.toZero X, fun j => j.elim0⟩
  uniq f := by
    obtain ⟨α, x⟩ := f
    have : α = FinPt.toZero X := FinPt.hom_ext fun _ => Subsingleton.elim _ _
    subst this
    congr
    funext j
    exact j.elim0

/-! ### Enriched diagrams -/

/-- An enriched diagram `𝒟 → sSet_*`: pointed simplicial sets `X(n)` with simplicial actions
`𝒟(m, n) × X(m) → X(n)` which are unital, associative and basepoint preserving. -/
structure EDiagram where
  /-- The values. -/
  obj : FinPt → PtSSet.{0}
  /-- The action in simplicial degree `q`. -/
  act : ∀ {m n : FinPt} (q : ℕ), DHom q m n → (obj m).obj (op ⦋q⦌) → (obj n).obj (op ⦋q⦌)
  act_natural : ∀ {m n : FinPt} {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (f : DHom q m n) (x : (obj m).obj (op ⦋q⦌)),
    act q' (f.map θ) (((obj m).map θ.op).toFun x) = ((obj n).map θ.op).toFun (act q f x)
  act_id : ∀ {m : FinPt} (q : ℕ) (x : (obj m).obj (op ⦋q⦌)), act q (DHom.id q m) x = x
  act_comp : ∀ {k m n : FinPt} (q : ℕ) (f : DHom q k m) (g : DHom q m n)
    (x : (obj k).obj (op ⦋q⦌)), act q (f.comp g) x = act q g (act q f x)
  act_point : ∀ {m n : FinPt} (q : ℕ) (f : DHom q m n), act q f ((obj m).obj (op ⦋q⦌)).point =
    ((obj n).obj (op ⦋q⦌)).point

namespace EDiagram

variable (D : EDiagram)

/-- A diagram is reduced when it sends `𝟎` to the point. -/
def IsReduced : Prop := ∀ q : ℕ, Subsingleton ((D.obj (FinPt.of 0)).obj (op ⦋q⦌))

end EDiagram

/-- The restriction of a Γ-space along `ξ : 𝒟 → ℱ`. -/
def ofGamma (B : GammaSpace.{0}) : EDiagram where
  obj := B.obj.obj
  act q f x := B.act f.α (op ⦋q⦌) x
  act_natural θ f x := B.act_naturality f.α θ.op x
  act_id q x := B.act_id (op ⦋q⦌) x
  act_comp q f g x := B.act_comp f.α g.α (op ⦋q⦌) x
  act_point q f := B.act_point f.α (op ⦋q⦌)

lemma isReduced_ofGamma (B : GammaSpace.{0}) : (ofGamma B).IsReduced := fun q => B.property _

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp
