module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.CutWordProduct
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cutting a free-factor hammock at its unmarked generators

Let
`C = Path(M ⊔ E)` on the vertex type `V` and `W = Path(M)`, the literal generating-subquiver
inclusion (`Cf M E`, `WM M E`, `Wf M`). For all `x y : V` there is an actual isomorphism of
simplicial sets

`H(C, W)(x, y) ≅ ∐_{(e_1, …, e_k)} ∏_{i=0}^{k} H(W, W)(b_i, a_{i+1})`

(`freeFactorIso`), where `k ≥ 0`, each `e_i ∈ E` goes from `a_i` to `b_i`, `b_0 = x`,
`a_{k+1} = y`, all ordered strings are allowed and the hom factors impose composability. The
string `(e_1, …, e_k)` is a list `σ`; the product is `ProdH x σ.reverse y`, the left-nested
product `H(x, a_1) × H(b_1, a_2) × ⋯ × H(b_k, y)`. The map sends a tuple of reduced words of
`H(W, W)` to the normal form of the word interleaving their images under the inclusion with the
constant `E` columns (`freeFactorIso_hom_app`); its inverse cuts every positive column before and
after each of its `E` letters and normalizes the blocks. Being simplicial, it commutes with every
row operator (followed by normalization), including empty blocks and `k = 0`.
-/

open CategoryTheory Quiver MonoidalCategory

universe w u v

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

variable {V : Type u} (M E : V → V → Type w)

/-- **The product of the hom factors** `H(W, W)(x, a_1) × ⋯ × H(W, W)(b_k, y)` for the letters
`σ = [e_k, …, e_1]` (listed from the last one). -/
noncomputable def ProdH (x : V) : List (Ltr E) → V → SSet
  | [], y => hom (⊤ : MorphismProperty (Wf M)) (x : Wf M) (y : Wf M)
  | l :: σ, y => ProdH x σ l.1 ⊗ hom (⊤ : MorphismProperty (Wf M)) (l.2.1 : Wf M) (y : Wf M)

variable {M E}

/-- The products of blocks, factorwise `blkIso`. -/
noncomputable def prodIso (x : V) : ∀ (σ : List (Ltr E)) (y : V), ProdH M E x σ y ≅ ProdSW M E x σ y
  | [], y => blkIso x y
  | l :: σ, y => tensorIso (prodIso x σ l.1) (blkIso l.2.1 y)

/-- Coproducts of isomorphisms. -/
def sigmaIso {ι : Type v} {X Y : ι → SSet.{v}} (e : ∀ i, X i ≅ Y i) :
    SigmaSS X ≅ SigmaSS Y where
  hom := sigmaMapSS fun i => (e i).hom
  inv := sigmaMapSS fun i => (e i).inv
  hom_inv_id := by
    ext n ⟨i, t⟩
    exact Sigma.ext rfl (heq_of_eq (congrArg (fun f => f.app n t) (e i).hom_inv_id))
  inv_hom_id := by
    ext n ⟨i, t⟩
    exact Sigma.ext rfl (heq_of_eq (congrArg (fun f => f.app n t) (e i).inv_hom_id))

/-- Reindexing a coproduct along the reversal of lists. -/
def revHom {ι : Type v} (X : List ι → SSet.{v}) :
    SigmaSS (fun σ : List ι => X σ.reverse) ⟶ SigmaSS X where
  app n := TypeCat.ofHom fun e => ⟨e.1.reverse, e.2⟩
  naturality _ _ _ := rfl

instance {ι : Type v} (X : List ι → SSet.{v}) : IsIso (revHom X) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · rintro ⟨σ, t⟩ ⟨σ', t'⟩ h
    have h1 := congrArg Sigma.fst h
    change σ.reverse = σ'.reverse at h1
    have h2 : σ = σ' := List.reverse_injective h1
    subst h2
    exact Sigma.ext rfl (heq_of_eq (eq_of_heq (Sigma.ext_iff.1 h).2))
  · rintro ⟨τ, s⟩
    obtain ⟨σ, rfl⟩ : ∃ σ : List ι, σ.reverse = τ := ⟨τ.reverse, List.reverse_reverse τ⟩
    exact ⟨⟨σ, s⟩, rfl⟩

/-- **The free-factor splitting** `∐_{(e_1, …, e_k)} ∏_i H(W, W)(b_i, a_{i+1}) ≅ H(C, W)(x, y)`. -/
noncomputable def freeFactorIso (x y : V) :
    SigmaSS (fun σ : List (Ltr E) => ProdH M E x σ.reverse y) ≅ hom (WM M E) (vx x) (vx y) :=
  asIso (revHom (fun σ => ProdH M E x σ y)) ≪≫ sigmaIso (fun σ => prodIso x σ y) ≪≫
    asIso (tupHom M E x y) ≪≫ cutIso x y

/-- **The map, explicitly**: a string and a tuple of reduced `W` words go to the normal form of
the word interleaving their images under the inclusion with the constant `E` columns. -/
lemma freeFactorIso_hom_app (x y : V) (n : SimplexCategoryᵒᵖ)
    (e : (SigmaSS (fun σ : List (Ltr E) => ProdH M E x σ.reverse y)).obj n) :
    ((freeFactorIso x y).hom.app n e).1 =
      norm (fromTup (n := n.unop.len) x e.1.reverse ((prodIso x e.1.reverse y).hom.app n e.2)).1.toPath :=
  rfl

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
