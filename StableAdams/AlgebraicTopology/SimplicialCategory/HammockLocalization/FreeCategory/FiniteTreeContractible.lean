module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.LeafCollapse
public import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.MappingSpaceInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hammock mapping objects of finite trees are contractible

For a finite nonempty oriented
tree quiver `T` (`DegreewiseHammockComparison.SignedPath.IsOrientedTree`), with every arrow of `Paths T` marked, every
hammock mapping object `H(Paths T)(a, b) ⟶ *` is a weak equivalence.

* `reduced_eq_nil`: in a path category of a one-vertex tree (no arrows) any two reduced
  hammock words with the same ends are equal, so `H(a, b)` is a point in every degree
  (`isIso_toTerminal_of_subsingleton`);
* `isOrientedTree_del`: deleting a leaf of an oriented tree gives an oriented tree;
* `finite_tree_hammock_contractible`: induction on the number of vertices, collapsing a leaf
  (Mathlib's degree-one vertex of a nontrivial finite tree) with the proved leaf-collapse
  weak equivalence `SimplicialIndexBarEvaluation.LeafCollapse.finite_tree_hammock_leaf_collapse`.

The infinite (not locally finite) case, via filtered unions of finite convex
subtrees, is not proved here.
-/

open CategoryTheory Limits

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.Tree

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.LeafCollapse

variable {T : Type u} [Quiver.{v} T]

/-! ### One-vertex trees -/

section Point

variable [Subsingleton T] (htree : IsOrientedTree T)

include htree in
lemma path_subsingleton (a b : Paths T) : Subsingleton (a ⟶ b) := by
  have noArrow : ∀ x y : T, (x ⟶ y) → False := fun x y e => by
    obtain rfl : x = y := Subsingleton.elim _ _
    exact htree.no_loops x e
  have h : ∀ (x y : T) (p q : Quiver.Path x y), p = q := by
    intro x y p q
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons _ e => exact (noArrow _ _ e).elim
    | cons _ e => exact (noArrow _ _ e).elim
  exact ⟨h a b⟩

include htree in
lemma vchain_subsingleton (q : ℕ) :
    Subsingleton (VChain (⊤ : MorphismProperty (Paths T)) q) := by
  have := path_subsingleton htree
  refine ⟨fun F G => ?_⟩
  obtain ⟨F, hF⟩ := F
  obtain ⟨G, hG⟩ := G
  have : F = G := CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := T) _ _) (fun _ _ _ => Subsingleton.elim _ _)
  subst this
  rfl

include htree in
lemma isId_of_subsingleton {q : ℕ} {F : VChain (⊤ : MorphismProperty (Paths T)) q}
    (e : Column F F) : Column.IsId e := by
  have := path_subsingleton htree
  cases e with
  | fwd α =>
    obtain rfl : α = 𝟙 _ := by ext; exact Subsingleton.elim _ _
    exact Column.IsId.fwd F
  | bwd β hβ =>
    obtain rfl : β = 𝟙 _ := by ext; exact Subsingleton.elim _ _
    exact Column.IsId.bwd F hβ

include htree in
lemma reduced_eq_nil {q : ℕ} {x y : VChain (⊤ : MorphismProperty (Paths T)) q}
    (w w' : Quiver.Path x y) (hw : RelativeCategoryHammocks.Hammock.IsReduced w) (hw' : RelativeCategoryHammocks.Hammock.IsReduced w') : w = w' := by
  have := vchain_subsingleton htree q
  have hcons : ∀ {x y : VChain (⊤ : MorphismProperty (Paths T)) q} {z : _} (p : Quiver.Path x z)
      (e : z ⟶ y), ¬ RelativeCategoryHammocks.Hammock.IsReduced (p.cons e) := by
    intro x y z p e hr
    obtain rfl : z = y := Subsingleton.elim _ _
    rw [RelativeCategoryHammocks.Hammock.isReduced_iff] at hr
    apply hr
    have hid := isId_of_subsingleton htree e
    cases p with
    | nil => rw [HasRedex]; exact hid
    | cons p e₀ =>
      rw [HasRedex]
      exact Or.inr (Or.inl hid)
  cases w with
  | nil =>
    cases w' with
    | nil => rfl
    | cons p e => exact (hcons p e hw').elim
  | cons p e => exact (hcons p e hw).elim

include htree in
/-- **In a one-vertex tree the hammock mapping object is a point.** -/
theorem isIso_toTerminal_of_subsingleton (a b : Paths T) :
    IsIso (terminal.from (hom (⊤ : MorphismProperty (Paths T)) a b)) := by
  obtain rfl : a = b := Subsingleton.elim (α := T) _ _
  have hX : IsTerminal (hom (⊤ : MorphismProperty (Paths T)) a a) :=
    PuncturedCellRetraction.isTerminalOfUnique _ fun n =>
      { default := RWord.nil (W := (⊤ : MorphismProperty (Paths T))) n a
        uniq := fun w => Subtype.ext (reduced_eq_nil htree w.1 _ w.2 isReduced_nil) }
  exact isIso_of_isTerminal hX terminalIsTerminal _

end Point

/-! ### Deleting a leaf -/

lemma undirected_del (lf : T) (a b : Del lf) :
    (undirected (Del lf)).Adj a b ↔ ((undirected T).induce {lf}ᶜ).Adj a b := by
  change (a ≠ b ∧ _) ↔ (a.val ≠ b.val ∧ _)
  rw [Ne, Subtype.ext_iff]
  rfl

lemma isOrientedTree_del (htree : IsOrientedTree T) {lf : T} [Fintype T] [DecidableEq T]
    [DecidableRel (undirected T).Adj] (hdeg : (undirected T).degree lf = 1) :
    IsOrientedTree (Del lf) where
  no_loops a e := htree.no_loops a.val e
  no_parallel a b e e' := htree.no_parallel a.val b.val e e'
  no_antiparallel a b e e' := htree.no_antiparallel a.val b.val e e'
  isTree := by
    have hG : undirected (Del lf) = (undirected T).induce {lf}ᶜ :=
      SimpleGraph.ext (funext fun a => funext fun b => propext (undirected_del lf a b))
    rw [hG]
    exact ⟨htree.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg,
      htree.isTree.isAcyclic.induce _⟩

/-! ### The induction -/

theorem contractible_aux (n : ℕ) : ∀ (T : Type u) [Quiver.{v} T] [Finite T],
    Nat.card T = n → IsOrientedTree T → ∀ a b : Paths T,
      SSetW.IsWeakEquivalence (terminal.from (hom (⊤ : MorphismProperty (Paths T)) a b)) := by
  induction n with
  | zero =>
    intro T _ _ hn _ a
    have : IsEmpty T := (Nat.card_eq_zero.1 hn).resolve_right (not_infinite_iff_finite.2 inferInstance)
    exact isEmptyElim (α := T) a
  | succ n ih =>
    intro T _ _ hn htree a b
    by_cases hT : n = 0
    · subst hT
      have : Subsingleton T := (Nat.card_eq_one_iff_unique.1 hn).1
      have := isIso_toTerminal_of_subsingleton htree a b
      exact SSetW.isWeakEquivalence_of_isIso _
    · classical
      have : Fintype T := Fintype.ofFinite T
      have : Nontrivial T := by
        rw [← Finite.one_lt_card_iff_nontrivial]
        omega
      obtain ⟨lf, hdeg⟩ := htree.isTree.exists_vert_degree_one_of_nontrivial
      obtain ⟨nb, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hdeg
      have hleaf : ∀ z, (undirected T).Adj lf z → z = nb := fun z hz => huniq z hz
      have hcol := finite_tree_hammock_leaf_collapse htree hadj hleaf a b
      have hcard : Nat.card (Del lf) = n := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          ← Nat.card_eq_fintype_card, hn]
        omega
      have hrest := ih (Del lf) hcard (isOrientedTree_del htree hdeg)
        ((collapse htree hadj hleaf).obj a) ((collapse htree hadj hleaf).obj b)
      have e : terminal.from (hom (⊤ : MorphismProperty (Paths T)) a b) =
          homMap (collapse htree hadj hleaf) (W := (⊤ : MorphismProperty (Paths T)))
            (W' := ⊤) (fun _ _ _ _ => trivial) a b ≫ terminal.from _ :=
        terminal.hom_ext _ _
      rw [e]
      exact hcol.comp hrest

/-- For a finite nonempty oriented tree
quiver `T`, every hammock mapping object `H(Paths T, Paths T)(a, b) ⟶ *` is weak. -/
theorem finite_tree_hammock_contractible [Finite T] (htree : IsOrientedTree T) (a b : Paths T) :
    SSetW.IsWeakEquivalence (terminal.from (hom (⊤ : MorphismProperty (Paths T)) a b)) :=
  contractible_aux _ T rfl htree a b

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.Tree
