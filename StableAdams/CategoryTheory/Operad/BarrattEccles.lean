module

public import StableAdams.CategoryTheory.Operad.Permutation
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Barratt–Eccles simplicial operad

* `tup P`: the simplicial set with `q`-simplices `Fin (q+1) → P`, faces deleting and degeneracies
  repeating an entry (`tup_δ_apply`, `tup_σ_apply`).
* `SimplicialOperad`: a unital symmetric simplicial operad, i.e. a family of simplicial sets with
  a unital symmetric operad structure in every simplicial degree (`SetOperad.Str`) such that every
  simplicial operator is a morphism of operads (equivalently: an operad in `(SSet, ×)`).
* `barrattEccles : SimplicialOperad`, `E(r)_q = (Σ_r)^{q+1}` with the relabeling right action and
  list substitution applied independently in all `q+1` coordinates (`barrattEccles_O`,
  `barrattEccles_act_apply`, `barrattEccles_comp_toList`).
* `identityList r q`: the constant identity lists. They are preserved by the simplicial
  operators, contain the unit and are closed under substitution (`identityList_map`,
  `identityList_unit`, `identityList_comp`).
-/

open CategoryTheory Limits Simplicial Opposite Equiv

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

open SetOperad PermList

/-! ### Pointwise powers of operad structures -/

namespace SetOperad

lemma castArity_pi {O : ℕ → Type u} (ι : Type u) {r r' : ℕ} (h : r = r') (x : ι → O r) (j : ι) :
    castArity (O := fun r => ι → O r) h x j = castArity h (x j) := by
  subst h; rfl

/-- The pointwise power of an operad structure. -/
def Str.pi {O : ℕ → Type u} (S : Str O) (ι : Type u) : Str (fun r => ι → O r) where
  act x τ j := S.act (x j) τ
  act_one x := funext fun j => S.act_one (x j)
  act_mul x σ τ := funext fun j => S.act_mul (x j) σ τ
  comp n x y j := S.comp n (x j) (fun a => y a j)
  unit _ := S.unit
  unit_comp n y := funext fun j => by rw [castArity_pi]; exact S.unit_comp n _
  comp_unit x := funext fun j => by rw [castArity_pi]; exact S.comp_unit _
  assoc n m x y z := funext fun j => by rw [castArity_pi]; exact S.assoc n m _ _ _
  equivariance_outer n x σ y := funext fun j => by
    rw [castArity_pi]; exact S.equivariance_outer n _ σ _
  equivariance_inner n x y τ := funext fun j => S.equivariance_inner n _ _ τ

end SetOperad

/-! ### Unital symmetric simplicial operads -/

/-- A unital symmetric simplicial operad: simplicial sets `O r` with an operad structure in every
simplicial degree, preserved by all simplicial operators. -/
structure SimplicialOperad where
  /-- The simplicial set of arity `r` operations. -/
  O : ℕ → SSet.{u}
  /-- The operad structure in simplicial degree `q`. -/
  str : ∀ q : SimplexCategoryᵒᵖ, SetOperad.Str (fun r => (O r).obj q)
  act_natural : ∀ {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') {r : ℕ} (x : (O r).obj q)
    (τ : Perm (Fin r)), (O r).map θ ((str q).act x τ) = (str q').act ((O r).map θ x) τ
  comp_natural : ∀ {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') {k : ℕ} (n : Fin k → ℕ)
    (x : (O k).obj q) (y : ∀ a, (O (n a)).obj q),
    (O (∑ a, n a)).map θ ((str q).comp n x y) =
      (str q').comp n ((O k).map θ x) (fun a => (O (n a)).map θ (y a))
  unit_natural : ∀ {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q'), (O 1).map θ (str q).unit = (str q').unit

namespace BarrattEccles

/-! ### The tuple simplicial set -/

variable (P : Type u)

/-- The simplicial set of tuples: `q`-simplices are `(q+1)`-tuples in `P`. -/
def tup : SSet.{u} where
  obj q := Fin (q.unop.len + 1) → P
  map θ := TypeCat.ofHom fun x => x ∘ θ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {P}

@[simp] lemma tup_map_apply {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') (x : (tup P).obj q) :
    (tup P).map θ x = x ∘ θ.unop.toOrderHom := rfl

/-- Faces delete an entry. -/
lemma tup_δ_apply {n : ℕ} (i : Fin (n + 2)) (x : (tup P) _⦋n + 1⦌) (j : Fin (n + 1)) :
    (tup P).δ i x j = x (i.succAbove j) := rfl

/-- Degeneracies repeat an entry. -/
lemma tup_σ_apply {n : ℕ} (i : Fin (n + 1)) (x : (tup P) _⦋n⦌) (j : Fin (n + 2)) :
    (tup P).σ i x j = x (i.predAbove j) := rfl

end BarrattEccles

/-! ### The Barratt–Eccles operad -/

open BarrattEccles

/-- **The Barratt–Eccles simplicial operad** `E(r)_q = (Σ_r)^{q+1}`: relabeling and list
substitution in every coordinate. -/
def barrattEccles : SimplicialOperad.{0} where
  O r := tup (Perm (Fin r))
  str q := permStr.pi (Fin (q.unop.len + 1))
  act_natural _ _ _ _ := rfl
  comp_natural _ _ _ _ _ := rfl
  unit_natural _ := rfl

namespace BarrattEccles

lemma barrattEccles_O (r : ℕ) (q : SimplexCategoryᵒᵖ) :
    (barrattEccles.O r).obj q = (Fin (q.unop.len + 1) → Perm (Fin r)) := rfl

/-- The right action relabels the inputs, independently in every coordinate. -/
lemma barrattEccles_act_apply {r : ℕ} {q : SimplexCategoryᵒᵖ} (x : (barrattEccles.O r).obj q)
    (τ : Perm (Fin r)) (j : Fin (q.unop.len + 1)) :
    (barrattEccles.str q).act x τ j = τ⁻¹ * x j := rfl

/-- Substitution in every coordinate: each letter of the outer list is replaced by the ordered
list of the inputs of its block. -/
lemma barrattEccles_comp_toList {k : ℕ} (n : Fin k → ℕ) {q : SimplexCategoryᵒᵖ}
    (x : (barrattEccles.O k).obj q) (y : ∀ a, (barrattEccles.O (n a)).obj q)
    (j : Fin (q.unop.len + 1)) :
    toList ((barrattEccles.str q).comp n x y j) =
      (toList (x j)).flatMap (fun a => (toList (y a j)).map (fun i => finSigmaFinEquiv ⟨a, i⟩)) :=
  toList_permComp _ _ _

lemma barrattEccles_unit {q : SimplexCategoryᵒᵖ} (j : Fin (q.unop.len + 1)) :
    (barrattEccles.str q).unit j = 1 := rfl

/-- The constant identity lists. -/
def identityList (r : ℕ) (q : SimplexCategoryᵒᵖ) : (barrattEccles.O r).obj q := fun _ => 1

lemma identityList_map {r : ℕ} {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    (barrattEccles.O r).map θ (identityList r q) = identityList r q' := rfl

lemma identityList_unit (q : SimplexCategoryᵒᵖ) : (barrattEccles.str q).unit = identityList 1 q :=
  rfl

lemma permComp_one {k : ℕ} (n : Fin k → ℕ) : permComp n 1 (fun _ => 1) = 1 := by
  apply toList_injective
  rw [toList_permComp, toList_one, toList_one]
  simp only [toList_one]
  exact enum k n

/-- Substituting identity lists produces the identity list: the constant identity lists form a
unital nonsymmetric (associative, by `SetOperad.Str.assoc`) suboperad. -/
lemma identityList_comp {k : ℕ} (n : Fin k → ℕ) (q : SimplexCategoryᵒᵖ) :
    (barrattEccles.str q).comp n (identityList k q) (fun a => identityList (n a) q) =
      identityList (∑ a, n a) q :=
  funext fun _ => permComp_one n

end BarrattEccles

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

end
