module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.InternalRightAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RankEquality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Graded (algebraic) permutative categories

* pointed simplicial objects `Xⁱ` (`i ∈ ℕ`) with `X⁰` the terminal (constant) object,
* group objects `G_i` acting on the right on each `Xⁱ_s`, naturally in `s`, with `G_0` trivial,
* a monoidal structure `⊗ : Xⁱ × Xʲ ⟶ X^{i+j}`, `⊗ : G_i × G_j ⟶ G_{i+j}` (group morphisms),
  compatible with the actions, strictly associative and unital, collapsing `∗ × Xʲ` and `Xⁱ × ∗`
  to the basepoint when `i, j > 0`,
* a symmetry lift `σ : Xⁱ × Xʲ ⟶ G_{i+j}` with target `(x ⊗ y) σ(x, y) = y ⊗ x`, natural and
  satisfying `σ(∗, a) = σ(a, ∗) = 1`, `σ(a, b) σ(b, a) = 1` and the hexagon
  `σ(a ⊗ b, c) = (1 ⊗ σ(b, c)) (σ(a, c) ⊗ 1)` (composition read left to right).

All identities are stated on generalized points `T ⟶ -`, which is equivalent to the identities of
morphisms (take `T` the source and the identity). Equal ranks are identified by equality transport
(`eqToHom`), the flat-ranked convention.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- A graded permutative category of right actions, internal to `C`, degreewise simplicial. -/
structure GradedPermCat where
  /-- the pointed simplicial objects `Xⁱ` -/
  X : ℕ → SimplicialObject C
  /-- the group objects `G_i` -/
  G : ℕ → C
  [grp : ∀ i, GrpObj (G i)]
  /-- the basepoints `∗_i` -/
  pt : ∀ i (s : SimplexCategoryᵒᵖ), 𝟙_ C ⟶ (X i).obj s
  pt_natural : ∀ i {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s'), pt i s ≫ (X i).map α = pt i s'
  /-- `X⁰ = ∗` (the terminal constant simplicial object) -/
  X_zero : ∀ s, IsTerminal ((X 0).obj s)
  /-- `G_0` is trivial -/
  G_zero : IsTerminal (G 0)
  /-- the right actions `Xⁱ_s × G_i ⟶ Xⁱ_s` -/
  act : ∀ i (s : SimplexCategoryᵒᵖ), InternalRightAct ((X i).obj s) (G i)
  act_natural : ∀ i {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') {T : C} (x : T ⟶ (X i).obj s)
    (g : T ⟶ G i), lift (x ≫ (X i).map α) g ≫ (act i s').act = (lift x g ≫ (act i s).act) ≫ (X i).map α
  /-- the tensor on objects -/
  tX : ∀ i j (s : SimplexCategoryᵒᵖ), (X i).obj s ⊗ (X j).obj s ⟶ (X (i + j)).obj s
  tX_natural : ∀ i j {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') {T : C} (x : T ⟶ (X i).obj s)
    (y : T ⟶ (X j).obj s), lift (x ≫ (X i).map α) (y ≫ (X j).map α) ≫ tX i j s' =
      (lift x y ≫ tX i j s) ≫ (X (i + j)).map α
  /-- the tensor on groups -/
  tG : ∀ i j, G i ⊗ G j ⟶ G (i + j)
  tG_one : ∀ i j {T : C}, lift (1 : T ⟶ G i) (1 : T ⟶ G j) ≫ tG i j = 1
  tG_mul : ∀ i j {T : C} (g g' : T ⟶ G i) (h h' : T ⟶ G j),
    lift (g * g') (h * h') ≫ tG i j = (lift g h ≫ tG i j) * (lift g' h' ≫ tG i j)
  /-- the tensor is compatible with the actions: `(x g) ⊗ (y h) = (x ⊗ y)(g ⊗ h)` -/
  tX_act : ∀ i j s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s) (g : T ⟶ G i)
    (h : T ⟶ G j), lift (lift x g ≫ (act i s).act) (lift y h ≫ (act j s).act) ≫ tX i j s =
      lift (lift x y ≫ tX i j s) (lift g h ≫ tG i j) ≫ (act (i + j) s).act
  /-- basepoint collapse for positive ranks -/
  collapse_left : ∀ i j s, 0 < i → 0 < j → ∀ {T : C} (y : T ⟶ (X j).obj s),
    lift (toUnit T ≫ pt i s) y ≫ tX i j s = toUnit T ≫ pt (i + j) s
  collapse_right : ∀ i j s, 0 < i → 0 < j → ∀ {T : C} (x : T ⟶ (X i).obj s),
    lift x (toUnit T ≫ pt j s) ≫ tX i j s = toUnit T ≫ pt (i + j) s
  /-- strict units -/
  tX_unit_left : ∀ j s {T : C} (u : T ⟶ (X 0).obj s) (y : T ⟶ (X j).obj s),
    lift u y ≫ tX 0 j s = y ≫ eqToHom (congrArg (fun k => (X k).obj s) (Nat.zero_add j).symm)
  tX_unit_right : ∀ i s {T : C} (x : T ⟶ (X i).obj s) (u : T ⟶ (X 0).obj s),
    lift x u ≫ tX i 0 s = x
  tG_unit_left : ∀ j {T : C} (u : T ⟶ G 0) (h : T ⟶ G j),
    lift u h ≫ tG 0 j = h ≫ eqToHom (congrArg G (Nat.zero_add j).symm)
  tG_unit_right : ∀ i {T : C} (g : T ⟶ G i) (u : T ⟶ G 0), lift g u ≫ tG i 0 = g
  /-- strict associativity -/
  tX_assoc : ∀ i j k s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s) (z : T ⟶ (X k).obj s),
    lift (lift x y ≫ tX i j s) z ≫ tX (i + j) k s ≫
        eqToHom (congrArg (fun r => (X r).obj s) (Nat.add_assoc i j k)) =
      lift x (lift y z ≫ tX j k s) ≫ tX i (j + k) s
  tG_assoc : ∀ i j k {T : C} (g : T ⟶ G i) (h : T ⟶ G j) (l : T ⟶ G k),
    lift (lift g h ≫ tG i j) l ≫ tG (i + j) k ≫ eqToHom (congrArg G (Nat.add_assoc i j k)) =
      lift g (lift h l ≫ tG j k) ≫ tG i (j + k)
  /-- the symmetry lift -/
  sig : ∀ i j (s : SimplexCategoryᵒᵖ), (X i).obj s ⊗ (X j).obj s ⟶ G (i + j)
  sig_natural_simp : ∀ i j {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') {T : C} (x : T ⟶ (X i).obj s)
    (y : T ⟶ (X j).obj s), lift (x ≫ (X i).map α) (y ≫ (X j).map α) ≫ sig i j s' = lift x y ≫ sig i j s
  /-- the target of `σ(x, y)` is `y ⊗ x` -/
  sig_tgt : ∀ i j s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s),
    lift (lift x y ≫ tX i j s) (lift x y ≫ sig i j s) ≫ (act (i + j) s).act =
      lift y x ≫ tX j i s ≫ eqToHom (congrArg (fun r => (X r).obj s) (Nat.add_comm j i))
  /-- naturality of `σ` along arrows `(x, g)`, `(y, h)` -/
  sig_natural : ∀ i j s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s) (g : T ⟶ G i)
    (h : T ⟶ G j),
    (lift g h ≫ tG i j) * (lift (lift x g ≫ (act i s).act) (lift y h ≫ (act j s).act) ≫ sig i j s) =
      (lift x y ≫ sig i j s) * (lift h g ≫ tG j i ≫ eqToHom (congrArg G (Nat.add_comm j i)))
  sig_unit_left : ∀ j s {T : C} (u : T ⟶ (X 0).obj s) (y : T ⟶ (X j).obj s),
    lift u y ≫ sig 0 j s = 1
  sig_unit_right : ∀ i s {T : C} (x : T ⟶ (X i).obj s) (u : T ⟶ (X 0).obj s),
    lift x u ≫ sig i 0 s = 1
  /-- `σ(a, b) σ(b, a) = 1` -/
  sig_sig : ∀ i j s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s),
    (lift x y ≫ sig i j s) * (lift y x ≫ sig j i s ≫ eqToHom (congrArg G (Nat.add_comm j i))) = 1
  /-- the hexagon `σ(a ⊗ b, c) = (1 ⊗ σ(b, c)) (σ(a, c) ⊗ 1)` -/
  hexagon : ∀ i j k s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s) (z : T ⟶ (X k).obj s),
    lift (lift x y ≫ tX i j s) z ≫ sig (i + j) k s ≫ eqToHom (congrArg G (Nat.add_assoc i j k)) =
      (lift 1 (lift y z ≫ sig j k s) ≫ tG i (j + k)) *
        (lift (lift x z ≫ sig i k s) 1 ≫ tG (i + k) j ≫
          eqToHom (congrArg G (rankHex i j k)))

attribute [instance] GradedPermCat.grp

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- A functor of graded permutative categories: degreewise simplicial pointed maps `Xⁱ ⟶ Yⁱ` and
group morphisms `G_i ⟶ H_i`, compatible with the actions, the tensors on objects and groups, and
the symmetry lifts. -/
structure GradedPermCat.Hom (P Q : GradedPermCat C) where
  /-- the maps of objects -/
  fX : ∀ i, P.X i ⟶ Q.X i
  /-- the maps of groups -/
  fG : ∀ i, P.G i ⟶ Q.G i
  fG_one : ∀ i {T : C}, (1 : T ⟶ P.G i) ≫ fG i = 1
  fG_mul : ∀ i {T : C} (g h : T ⟶ P.G i), (g * h) ≫ fG i = (g ≫ fG i) * (h ≫ fG i)
  pt : ∀ i s, P.pt i s ≫ (fX i).app s = Q.pt i s
  act : ∀ i s {T : C} (x : T ⟶ (P.X i).obj s) (g : T ⟶ P.G i),
    (lift x g ≫ (P.act i s).act) ≫ (fX i).app s = lift (x ≫ (fX i).app s) (g ≫ fG i) ≫ (Q.act i s).act
  tX : ∀ i j s {T : C} (x : T ⟶ (P.X i).obj s) (y : T ⟶ (P.X j).obj s),
    (lift x y ≫ P.tX i j s) ≫ (fX (i + j)).app s = lift (x ≫ (fX i).app s) (y ≫ (fX j).app s) ≫ Q.tX i j s
  tG : ∀ i j {T : C} (g : T ⟶ P.G i) (h : T ⟶ P.G j),
    (lift g h ≫ P.tG i j) ≫ fG (i + j) = lift (g ≫ fG i) (h ≫ fG j) ≫ Q.tG i j
  sig : ∀ i j s {T : C} (x : T ⟶ (P.X i).obj s) (y : T ⟶ (P.X j).obj s),
    (lift x y ≫ P.sig i j s) ≫ fG (i + j) = lift (x ≫ (fX i).app s) (y ≫ (fX j).app s) ≫ Q.sig i j s

end StableAdams.AlgebraicPermutativeCategories
