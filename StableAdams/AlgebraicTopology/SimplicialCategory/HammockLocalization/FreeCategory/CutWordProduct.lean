module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactorBlock
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cut words as a coproduct of products

For a list
`σ = [e_k, …, e_1]` of `E` letters (`e_i : a_i ⟶ b_i`, listed from the last one; every list is
allowed, the factors impose composability), `ProdSW x σ y` is the product
`SW(x, a_1) × SW(b_1, a_2) × ⋯ × SW(b_k, y)` (left nested) and

* `fromTup`: a tuple of reduced `W` words is the cut word interleaving them with the letters;
* `tupIso : ∐_σ ProdSW x σ y ≅ CutSS x y`, an isomorphism of simplicial sets (row operators act
  blockwise, `fromTup_restrict`), including `k = 0` and empty blocks.
-/

open CategoryTheory Quiver MonoidalCategory

universe w u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

variable {V : Type u} (M E : V → V → Type w)

/-- `E` letters with their endpoints. -/
abbrev Ltr : Type (max u w) := Σ (a b : V), E a b

/-- **The product of the blocks** `SW(x, a_1) × SW(b_1, a_2) × ⋯ × SW(b_k, y)` for the letters
`σ = [e_k, …, e_1]`. -/
noncomputable def ProdSW (x : V) : List (Ltr E) → V → SSet
  | [], y => SW M E x y
  | l :: σ, y => ProdSW x σ l.1 ⊗ SW M E l.2.1 y

variable {M E}

/-- The cut word of a tuple of reduced `W` words. -/
noncomputable def fromTup {n : ℕ} (x : V) : (σ : List (Ltr E)) → {y : V} →
    (ProdSW M E x σ y).obj (Opposite.op (SimplexCategory.mk n)) → CutW M E n x y
  | [], _, w => ⟨EW.blk w.1.1, by
      change EW.blk (norm w.1.1) = EW.blk w.1.1
      rw [norm_of_isReduced w.1.2], w.2⟩
  | ⟨a, b, e⟩ :: σ, _, t => ⟨EW.ex (fromTup x σ t.1).1 e t.2.1.1, by
      change EW.ex (EW.bnorm (fromTup x σ t.1).1) e (norm t.2.1.1) = _
      rw [(fromTup x σ t.1).2.1, norm_of_isReduced t.2.1.2], (fromTup x σ t.1).2.2, t.2.2⟩

lemma fromTup_restrict {n m : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (x : V) :
    ∀ (σ : List (Ltr E)) {y : V} (t : (ProdSW M E x σ y).obj (Opposite.op (SimplexCategory.mk n))),
      fromTup x σ ((ProdSW M E x σ y).map θ.op t) = CutW.restrict θ (fromTup x σ t)
  | [], _, w => rfl
  | ⟨a, b, e⟩ :: σ, _, t => by
    apply Subtype.ext
    change EW.ex (fromTup x σ ((ProdSW M E x σ a).map θ.op t.1)).1 e _ = _
    rw [fromTup_restrict θ x σ t.1]
    rfl

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

variable {V : Type u} {M E : V → V → Type w}

lemma EW.ex_inj {q : ℕ} {F G : Ch M E q} {a b a' b' : V} {r : EW F (cc q a)} {e : E a b}
    {p : Path (cc q b) G} {r' : EW F (cc q a')} {e' : E a' b'} {p' : Path (cc q b') G}
    (h : EW.ex r e p = EW.ex r' e' p') : a = a' ∧ b = b' ∧ HEq r r' ∧ HEq e e' ∧ HEq p p' := by
  cases h; exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

lemma isReduced_of_norm_eq {q : ℕ} {F G : Ch M E q} {p : Path F G} (h : norm p = p) :
    RelativeCategoryHammocks.Hammock.IsReduced p := h ▸ norm_isReduced p

lemma exists_fromTup {n : ℕ} {x : V} {G : Ch M E n} (r : EW (cc n x) G) :
    ∀ (y : V) (hG : G = cc n y), r.bnorm = r → r.AllW →
      ∃ (σ : List (Ltr E)) (t : (ProdSW M E x σ y).obj (Opposite.op (SimplexCategory.mk n))),
        HEq (fromTup x σ t).1 r := by
  induction r with
  | blk p =>
    intro y hG hr hW
    subst hG
    have hp : norm p = p := by
      have := hr; change EW.blk (norm p) = EW.blk p at this; injection this
    exact ⟨[], ⟨⟨p, isReduced_of_norm_eq hp⟩, hW⟩, HEq.rfl⟩
  | @ex a b G' r e p ih =>
    intro y hG hr hW
    subst hG
    have hr' := hr
    change EW.ex (EW.bnorm r) e (norm p) = EW.ex r e p at hr'
    obtain ⟨-, -, h1, -, h3⟩ := EW.ex_inj hr'
    obtain ⟨σ, t, ht⟩ := ih a rfl (eq_of_heq h1) hW.1
    refine ⟨⟨a, b, e⟩ :: σ, (t, ⟨⟨p, isReduced_of_norm_eq (eq_of_heq h3)⟩, hW.2⟩), ?_⟩
    change HEq (EW.ex (fromTup x σ t).1 e p) (EW.ex r e p)
    rw [eq_of_heq ht]

lemma fromTup_inj {n : ℕ} {x : V} : ∀ (σ σ' : List (Ltr E)) {y : V}
    (t : (ProdSW M E x σ y).obj (Opposite.op (SimplexCategory.mk n)))
    (t' : (ProdSW M E x σ' y).obj (Opposite.op (SimplexCategory.mk n))),
    (fromTup x σ t).1 = (fromTup x σ' t').1 → σ = σ' ∧ HEq t t'
  | [], [], _, t, t', h => by
    change EW.blk t.1.1 = EW.blk t'.1.1 at h
    exact ⟨rfl, heq_of_eq (Subtype.ext (Subtype.ext (EW.blk.inj h)))⟩
  | [], ⟨a, b, e⟩ :: σ', _, t, t', h => by
    change EW.blk t.1.1 = EW.ex _ e _ at h
    cases h
  | ⟨a, b, e⟩ :: σ, [], _, t, t', h => by
    change EW.ex _ e _ = EW.blk t'.1.1 at h
    cases h
  | ⟨a, b, e⟩ :: σ, ⟨a', b', e'⟩ :: σ', _, t, t', h => by
    change EW.ex (fromTup x σ t.1).1 e t.2.1.1 = EW.ex (fromTup x σ' t'.1).1 e' t'.2.1.1 at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := EW.ex_inj h
    subst h1 h2
    obtain rfl := eq_of_heq h4
    obtain ⟨rfl, ht⟩ := fromTup_inj σ σ' t.1 t'.1 (eq_of_heq h3)
    have : t.2 = t'.2 := Subtype.ext (Subtype.ext (eq_of_heq h5))
    exact ⟨rfl, heq_of_eq (Prod.ext (eq_of_heq ht) this)⟩

variable (M E) in
/-- **Tuples of blocks as cut words.** -/
noncomputable def tupHom (x y : V) : SigmaSS (fun σ => ProdSW M E x σ y) ⟶ CutSS M E x y where
  app n := TypeCat.ofHom fun e => fromTup (n := n.unop.len) x e.1 e.2
  naturality n m f := by
    ext e
    exact fromTup_restrict f.unop x e.1 e.2

lemma tupHom_bijective (x y : V) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((tupHom M E x y).app n) := by
  constructor
  · rintro ⟨σ, t⟩ ⟨σ', t'⟩ h
    obtain ⟨rfl, ht⟩ := fromTup_inj σ σ' t t' (congrArg Subtype.val h)
    exact Sigma.ext rfl ht
  · intro r
    obtain ⟨σ, t, ht⟩ := exists_fromTup r.1 y rfl r.2.1 r.2.2
    exact ⟨⟨σ, t⟩, Subtype.ext (eq_of_heq ht)⟩

instance (x y : V) : IsIso (tupHom M E x y) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => ?_
  exact (isIso_iff_bijective _).2 (tupHom_bijective x y n)

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
