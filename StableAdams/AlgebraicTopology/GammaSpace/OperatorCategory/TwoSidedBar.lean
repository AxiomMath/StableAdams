module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two-sided bar constructions over simplicially enriched categories

A simplicially enriched
category with object type `O` (`SCat`: hom simplicial sets, identities and diagrammatic
composition in every simplicial degree, preserved by all simplicial operators) has, in every
simplicial degree `r`, an ordinary category `Lev S r` with objects `O`; the operators give
identity-on-objects functors `res θ`. Left modules `X` (`LMod`: simplicial sets `X(a)` with
actions `S(a, b) × X(a) → X(b)`) and right modules `M` (`RMod`: `M(b) × S(a, b) → M(a)`).

* `BarSet M X q r = ∐_{a₀ → ⋯ → a_q in Lev S r} M(a_q)_r × X(a₀)_r`, i.e. the coproduct over
  object tuples of `M(a_q) × S(a_{q-1}, a_q) × ⋯ × S(a₀, a₁) × X(a₀)` in degree `r`;
* `bar M X`: the bisimplicial set, outer index `q` (faces compose neighbouring operators, apply
  the last action to `X` or the first to `M`; degeneracies insert identities), inner index `r`;
* functoriality in module maps (`barMapR`, `barMapL`) and in identity-on-objects enriched
  functors (`barMapF`).

Universe-general: labels (left modules, enriched
diagrams, Γ-spaces) in `SSet.{u}` / `PtSSet.{u}`; the operator categories and right modules
stay in universe `0` (lifted by `ULift` where they meet the labels).
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.SBar

/-- A simplicially enriched category with object type `O`, in diagrammatic order. -/
structure SCat (O : Type) where
  /-- Hom simplicial sets. -/
  hom : O → O → SSet.{0}
  /-- Identities. -/
  id : ∀ (a : O) (r : SimplexCategoryᵒᵖ), (hom a a).obj r
  /-- Composition `f ≫ g`. -/
  comp : ∀ {a b c : O} {r : SimplexCategoryᵒᵖ}, (hom a b).obj r → (hom b c).obj r → (hom a c).obj r
  id_comp : ∀ {a b : O} {r : SimplexCategoryᵒᵖ} (f : (hom a b).obj r), comp (id a r) f = f
  comp_id : ∀ {a b : O} {r : SimplexCategoryᵒᵖ} (f : (hom a b).obj r), comp f (id b r) = f
  assoc : ∀ {a b c d : O} {r : SimplexCategoryᵒᵖ} (f : (hom a b).obj r) (g : (hom b c).obj r)
    (h : (hom c d).obj r), comp (comp f g) h = comp f (comp g h)
  map_id : ∀ {a : O} {r r' : SimplexCategoryᵒᵖ} (θ : r ⟶ r'), (hom a a).map θ (id a r) = id a r'
  map_comp : ∀ {a b c : O} {r r' : SimplexCategoryᵒᵖ} (θ : r ⟶ r') (f : (hom a b).obj r)
    (g : (hom b c).obj r), (hom a c).map θ (comp f g) = comp ((hom a b).map θ f) ((hom b c).map θ g)

variable {O : Type} (S : SCat O)

/-- A left module: simplicial sets with a unital associative natural action. -/
structure LMod where
  /-- Values. -/
  obj : O → SSet.{u}
  /-- The action `f · x`. -/
  act : ∀ {a b : O} {r : SimplexCategoryᵒᵖ}, (S.hom a b).obj r → (obj a).obj r → (obj b).obj r
  act_id : ∀ {a : O} {r : SimplexCategoryᵒᵖ} (x : (obj a).obj r), act (S.id a r) x = x
  act_comp : ∀ {a b c : O} {r : SimplexCategoryᵒᵖ} (f : (S.hom a b).obj r) (g : (S.hom b c).obj r)
    (x : (obj a).obj r), act (S.comp f g) x = act g (act f x)
  natural : ∀ {a b : O} {r r' : SimplexCategoryᵒᵖ} (θ : r ⟶ r') (f : (S.hom a b).obj r)
    (x : (obj a).obj r), (obj b).map θ (act f x) = act ((S.hom a b).map θ f) ((obj a).map θ x)

/-- A right module: simplicial sets with a unital associative natural right action. -/
structure RMod where
  /-- Values. -/
  obj : O → SSet.{0}
  /-- The action `μ · f`. -/
  act : ∀ {a b : O} {r : SimplexCategoryᵒᵖ}, (obj b).obj r → (S.hom a b).obj r → (obj a).obj r
  act_id : ∀ {a : O} {r : SimplexCategoryᵒᵖ} (μ : (obj a).obj r), act μ (S.id a r) = μ
  act_comp : ∀ {a b c : O} {r : SimplexCategoryᵒᵖ} (μ : (obj c).obj r) (f : (S.hom a b).obj r)
    (g : (S.hom b c).obj r), act μ (S.comp f g) = act (act μ g) f
  natural : ∀ {a b : O} {r r' : SimplexCategoryᵒᵖ} (θ : r ⟶ r') (μ : (obj b).obj r)
    (f : (S.hom a b).obj r), (obj a).map θ (act μ f) = act ((obj b).map θ μ) ((S.hom a b).map θ f)

variable {S}

/-! ### The bar -/

variable (M : RMod S) (X : LMod S)

/-- `[n'] → [n]` as a functor of posets. -/
abbrev tc {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) : Fin (n' + 1) ⥤ Fin (n + 1) :=
  (SimplexCategory.toCat.map θ).toFunctor

/-! ### Functoriality -/

variable {M X}

/-! ### Change of enriched category -/

end StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.SBar
