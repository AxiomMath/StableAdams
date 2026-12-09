module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SimplicialCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.ColumnRefinement
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.CutInvariant

@[expose] public section

/-!
# Hammocks of a free factor are cut words

The simplicial isomorphism, in the form
`H(C, W)(x, y) ≅ {cut words with reduced W blocks}`: for `C = Path(M ⊔ E)`, `W = Path(M)`:

* `EW.restrict`: row operators act on cut words blockwise (the `E` columns are constant and stay
  constant);
* `CutSS x y`: the simplicial set of cut words from `x` to `y` all of whose blocks are reduced words
  of `W` columns, with the row operators followed by block normalization;
* `cutIso x y : CutSS x y ≅ H(C, W)(x, y)`: re-insert the `E` columns and normalize (`cutHom`),
  a bijection in every degree (`cutHom_bijective`; injectivity through the cut invariant `inv`).
-/

open CategoryTheory Quiver

universe w u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {V : Type u} {M E : V → V → Type w}

/-! ### Row operators on cut words -/

namespace EW

variable {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)

/-- **Row operators act blockwise.** -/
def restrict {F : Ch M E q} : {G : Ch M E q} → EW F G → EW (F.restrict θ) (G.restrict θ)
  | _, blk r => blk ((restrictQ θ).mapPath r)
  | _, ex r e r' => ex (restrict r) e ((restrictQ θ).mapPath r')

lemma toPath_restrict {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G),
    (r.restrict θ).toPath = (restrictQ θ).mapPath r.toPath
  | _, blk r => rfl
  | _, ex r e r' => by
    simp only [restrict, toPath]
    rw [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact congrArg (fun t => (Path.cons t (eCol e)).comp ((restrictQ θ).mapPath r'))
      (toPath_restrict r)

lemma isWCol_restrict {F G : Ch M E q} (c : Column F G) (hc : IsWCol c) :
    IsWCol (c.restrict θ) := by
  cases c with
  | fwd α => exact fun j => hc _
  | bwd β hβ => trivial

lemma allWP_restrict {F : Ch M E q} : ∀ {G : Ch M E q} (r : Path F G), AllWP r →
    AllWP ((restrictQ θ).mapPath r)
  | _, Path.nil, _ => trivial
  | _, Path.cons r c, h => ⟨allWP_restrict r h.1, isWCol_restrict θ c h.2⟩

lemma allW_restrict {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G), r.AllW → (r.restrict θ).AllW
  | _, blk r, h => allWP_restrict θ r h
  | _, ex r _ r', h => ⟨allW_restrict r h.1, allWP_restrict θ r' h.2⟩

lemma bnorm_restrict_bnorm {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G),
    ((r.bnorm).restrict θ).bnorm = (r.restrict θ).bnorm
  | _, blk r => congrArg blk (norm_restrict_norm θ r)
  | _, ex r e r' => congrArg₂ (fun A B => ex A e B) (bnorm_restrict_bnorm r)
      (norm_restrict_norm θ r')

lemma restrict_id {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G),
    r.restrict (𝟙 (SimplexCategory.mk q)) = r
  | _, blk r => congrArg blk (restrictQ_mapPath_id r)
  | _, ex r e r' => congrArg₂ (fun A B => ex A e B) (restrict_id r) (restrictQ_mapPath_id r')

lemma restrict_comp {p' : ℕ} (θ' : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G),
    r.restrict (θ' ≫ θ) = (r.restrict θ).restrict θ'
  | _, blk r => congrArg blk (restrictQ_mapPath_comp θ' θ r)
  | _, ex r e r' => congrArg₂ (fun A B => ex A e B) (restrict_comp θ' r)
      (restrictQ_mapPath_comp θ' θ r')

end EW

/-! ### The simplicial set of cut words -/

variable (M E) in
/-- Cut words from `x` to `y` of width `q` whose blocks are reduced words of `W` columns. -/
abbrev CutW (q : ℕ) (x y : V) : Type _ :=
  {r : EW (cc (M := M) (E := E) q x) (cc q y) // r.bnorm = r ∧ r.AllW}

/-- Normalized row operators on cut words. -/
noncomputable def CutW.restrict {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {x y : V} (r : CutW M E q x y) : CutW M E p x y :=
  ⟨(r.1.restrict θ).bnorm, EW.bnorm_bnorm _, EW.allW_bnorm _ (EW.allW_restrict θ _ r.2.2)⟩

variable (M E) in
/-- **The simplicial set of cut words.** -/
noncomputable def CutSS (x y : V) : SSet where
  obj n := CutW M E n.unop.len x y
  map {n m} f := TypeCat.ofHom fun r => CutW.restrict f.unop r
  map_id n := by
    ext r
    change ((r.1).restrict (𝟙 _)).bnorm = r.1
    exact (congrArg EW.bnorm (EW.restrict_id r.1)).trans r.2.1
  map_comp f g := by
    ext r
    change (r.1.restrict (g.unop ≫ f.unop)).bnorm = ((r.1.restrict f.unop).bnorm.restrict g.unop).bnorm
    rw [EW.restrict_comp, EW.bnorm_restrict_bnorm]
    rfl

/-- **Re-insert the `E` columns and normalize.** -/
noncomputable def cutHom (x y : V) : CutSS M E x y ⟶ hom (WM M E) (vx x) (vx y) where
  app n := TypeCat.ofHom fun r => (⟨norm r.1.toPath, norm_isReduced _⟩ : RWord _ _ _ _)
  naturality n m f := by
    ext r
    apply Subtype.ext
    change norm ((r.1.restrict f.unop).bnorm.toPath) =
      norm ((restrictQ f.unop).mapPath (norm r.1.toPath))
    rw [EW.norm_toPath_bnorm, EW.toPath_restrict, norm_restrict_norm]
    rfl

lemma cutHom_bijective (x y : V) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((cutHom (M := M) (E := E) x y).app n) := by
  constructor
  · intro r r' h
    have h1 := congrArg (fun w : RWord _ _ _ _ => inv w.1) h
    change inv (norm r.1.toPath) = inv (norm r'.1.toPath) at h1
    rw [inv_norm, inv_norm, inv_toPath _ r.2.2, inv_toPath _ r'.2.2, r.2.1, r'.2.1] at h1
    exact Subtype.ext h1
  · intro w
    refine ⟨⟨inv w.1, EW.bnorm_bnorm _, allW_inv _⟩, Subtype.ext ?_⟩
    change norm (inv w.1).toPath = w.1
    rw [norm_toPath_inv, norm_of_isReduced w.2]

instance (x y : V) : IsIso (cutHom (M := M) (E := E) x y) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => ?_
  exact (isIso_iff_bijective _).2 (cutHom_bijective x y n)

/-- **`H(C, W)(x, y)` is isomorphic to the simplicial set of cut words.** -/
noncomputable def cutIso (x y : V) : CutSS M E x y ≅ hom (WM M E) (vx x) (vx y) :=
  asIso (cutHom x y)

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
