module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bisimplicial set of a functor and its augmentations

For a functor `F : A ⥤ B` of small categories, `W F` is the bisimplicial set whose
`(p, q)`-simplices are triples `(a₀ → ⋯ → a_p, u : F(a_p) ⟶ b₀, b₀ → ⋯ → b_q)`. The horizontal
operator `δ` restricts the `a`-chain and replaces `u` by `F(a_{δ(p'),p}) ≫ u`; the vertical
operator `ε` restricts the `b`-chain and replaces `u` by `u ≫ b_{0,ε(0)}`. The inner index is `p`
(the `a`-direction), the outer index is `q`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace CommaNerve

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SSet

/-! ### Chains -/

lemma chain_map_comp {C : Type*} [Category C] {n : ℕ} (x : Fin (n + 1) ⥤ C)
    {i j k : Fin (n + 1)} (f : i ⟶ j) (g : j ⟶ k) (h : i ⟶ k) : x.map f ≫ x.map g = x.map h := by
  rw [← x.map_comp]
  exact congrArg x.map (Subsingleton.elim _ _)

lemma chain_map_id {C : Type*} [Category C] {n : ℕ} (x : Fin (n + 1) ⥤ C) {i : Fin (n + 1)}
    (f : i ⟶ i) : x.map f = 𝟙 _ := by
  rw [Subsingleton.elim f (𝟙 i), x.map_id]

variable {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B)

/-! ### Cells -/

/-- A `(p, q)`-simplex of `W F`: an `a`-chain, a `b`-chain and `u : F(a_p) ⟶ b₀`. -/
structure Cell (p q : SimplexCategory) where
  /-- The chain `a₀ → ⋯ → a_p` of `A`. -/
  a : ComposableArrows A p.len
  /-- The chain `b₀ → ⋯ → b_q` of `B`. -/
  b : ComposableArrows B q.len
  /-- The connecting arrow `u : F(a_p) ⟶ b₀`. -/
  u : F.obj (a.obj (Fin.last p.len)) ⟶ b.obj 0

variable {F}

lemma Cell.mk_congr {p q : SimplexCategory} {a : ComposableArrows A p.len}
    {b : ComposableArrows B q.len} {u u' : F.obj (a.obj (Fin.last p.len)) ⟶ b.obj 0}
    (h : u = u') : Cell.mk (F := F) a b u = Cell.mk a b u' := by
  rw [h]

variable (F)

/-- The horizontal operator: restrict the `a`-chain, `u ↦ F(a_{δ(p'),p}) ≫ u`. -/
def hmap {p p' q : SimplexCategory} (δ : p' ⟶ p) (c : Cell F p q) : Cell F p' q :=
  ⟨(nerve A).map δ.op c.a, c.b,
    F.map (c.a.map (homOfLE (Fin.le_last (δ.toOrderHom (Fin.last _))))) ≫ c.u⟩

/-- The vertical operator: restrict the `b`-chain, `u ↦ u ≫ b_{0,ε(0)}`. -/
def vmap {p q q' : SimplexCategory} (ε : q' ⟶ q) (c : Cell F p q) : Cell F p q' :=
  ⟨c.a, (nerve B).map ε.op c.b, c.u ≫ c.b.map (homOfLE (Fin.zero_le (ε.toOrderHom 0)))⟩

lemma hmap_id {p q : SimplexCategory} (c : Cell F p q) : hmap F (𝟙 p) c = c := by
  obtain ⟨a, b, u⟩ := c
  refine Cell.mk_congr ?_
  exact (by rw [chain_map_id, F.map_id, Category.id_comp] :
    F.map (a.map (homOfLE (le_refl (Fin.last p.len)))) ≫ u = u)

lemma hmap_comp {p p' p'' q : SimplexCategory} (δ : p' ⟶ p) (δ' : p'' ⟶ p') (c : Cell F p q) :
    hmap F (δ' ≫ δ) c = hmap F δ' (hmap F δ c) := by
  obtain ⟨a, b, u⟩ := c
  refine Cell.mk_congr ?_
  change F.map (a.map (homOfLE _)) ≫ u = F.map (a.map (homOfLE _)) ≫ F.map (a.map (homOfLE _)) ≫ u
  rw [← F.map_comp_assoc, chain_map_comp]

lemma vmap_id {p q : SimplexCategory} (c : Cell F p q) : vmap F (𝟙 q) c = c := by
  obtain ⟨a, b, u⟩ := c
  refine Cell.mk_congr ?_
  exact (by rw [chain_map_id, Category.comp_id] : u ≫ b.map (homOfLE (le_refl 0)) = u)

lemma vmap_comp {p q q' q'' : SimplexCategory} (ε : q' ⟶ q) (ε' : q'' ⟶ q') (c : Cell F p q) :
    vmap F (ε' ≫ ε) c = vmap F ε' (vmap F ε c) := by
  obtain ⟨a, b, u⟩ := c
  refine Cell.mk_congr ?_
  change u ≫ b.map (homOfLE _) = (u ≫ b.map (homOfLE _)) ≫ b.map (homOfLE _)
  rw [Category.assoc, chain_map_comp]

lemma hmap_vmap {p p' q q' : SimplexCategory} (δ : p' ⟶ p) (ε : q' ⟶ q) (c : Cell F p q) :
    hmap F δ (vmap F ε c) = vmap F ε (hmap F δ c) := by
  obtain ⟨a, b, u⟩ := c
  exact Cell.mk_congr (Category.assoc _ _ _).symm

/-! ### The bisimplicial set `W` -/

/-- The simplicial set `p ↦ W_{p,q}` for fixed `q`. -/
def col (q : SimplexCategory) : SSet.{u} where
  obj p := Cell F p.unop q
  map δ := ↾hmap F δ.unop
  map_id p := by ext c; exact hmap_id F c
  map_comp δ δ' := by ext c; exact hmap_comp F δ.unop δ'.unop c

/-- **The bisimplicial set `W`**: outer degree `q`, inner degree `p`. -/
def W : BisSet.{u} where
  obj q := col F q.unop
  map ε :=
    { app _ := ↾vmap F ε.unop
      naturality _ _ δ := by ext c; exact (hmap_vmap F δ.unop ε.unop c).symm }
  map_id _ := by ext p c; exact vmap_id F c
  map_comp ε ε' := by ext p c; exact vmap_comp F ε.unop ε'.unop c

@[simp] lemma W_obj_obj (p q : SimplexCategoryᵒᵖ) : ((W F).obj q).obj p = Cell F p.unop q.unop :=
  rfl

/-- The bisimplicial set `c(N A)`, constant in the outer direction. -/
abbrev constNA : BisSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (nerve A)

/-- The bisimplicial set `c(N B)`, constant in the inner direction. -/
abbrev constNB : BisSet.{u} := nerve B ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The augmentation `v : W ⟶ c(N A)`, keeping the `a`-chain. -/
def augV : W F ⟶ constNA (A := A) where
  app _ :=
    { app _ := ↾fun c => c.a
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The augmentation `w : W ⟶ c(N B)`, keeping the `b`-chain. -/
def augW : W F ⟶ constNB (B := B) where
  app _ :=
    { app _ := ↾fun c => c.b
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- `diag c(N A) ≅ N A`. -/
def diagConstNA : diag.obj (constNA (A := A)) ≅ nerve A :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro _ _ _; rfl)

/-- `diag c(N B) ≅ N B`. -/
def diagConstNB : diag.obj (constNB (B := B)) ≅ nerve B :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro _ _ _; rfl)

end CommaNerve

end StableAdams.ArithmeticFractureSquare
