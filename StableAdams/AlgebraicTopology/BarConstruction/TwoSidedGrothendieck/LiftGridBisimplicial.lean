module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.Basic
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Two-sided Grothendieck construction: the covariant case and the lift-grid bisimplicial set

Complements to `SignedWordHammockDiagram.TwoSided`:

* `toGrothendieck`, `toGrothendieck_isEquivalence`, `toGrothendieck_forget`: **the covariant
  special case `F = *`** (`F` constant at a category `T` with one object and thin hom-sets, e.g.
  any terminal category) is the ordinary Grothendieck construction `Grothendieck G`, compatibly
  with the projections;
* `liftGridCat π : SimplexCategoryᵒᵖ ⥤ Cat`: the simplicial category `𝓛_•(π)`, with
  `𝓛_n(π) = Σ_c Lifts π c` the disjoint union (`Sigma` category) and operators the restrictions
  `liftRestrict`;
* `liftGridBisimplicial π := liftGridCat π ⋙ nerveFunctor`, whose `(n, m)` simplices are
  `D_{n,m} = N 𝓛_n(π)_m`.
-/

open CategoryTheory Opposite Simplicial

universe v u v₁ u₁

namespace StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

/-! ### The covariant special case `F = *` -/

section Special

variable {W : Type u} [Category.{v} W] (T : Cat.{v₁, u₁}) [Unique T] [Quiver.IsThin T]
  (G : W ⥤ Cat.{v₁, u₁})

/-- The constant functor at `T`, the `F = *` of the convention. -/
abbrev constF : Wᵒᵖ ⥤ Cat.{v₁, u₁} := (Functor.const Wᵒᵖ).obj T

omit [Unique T] [Quiver.IsThin T] in
lemma constF_obj (u : W) (A : T) {w : W} (f : w ⟶ u) :
    ((constF T).map f.op).toFunctor.obj A = A := rfl

/-- The comparison `𝒬(*, W, G) ⥤ Grothendieck G`, `(A, w, B) ↦ (w, B)`, `(u, a, b) ↦ (u, b)`. -/
def toGrothendieck : Obj (constF (W := W) T) G ⥤ Grothendieck G where
  obj X := ⟨X.w, X.B⟩
  map f := ⟨Hom.u f, Hom.b f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

omit [Unique T] [Quiver.IsThin T] in
/-- The comparison commutes with the projections to `W`. -/
theorem toGrothendieck_forget :
    toGrothendieck T G ⋙ Grothendieck.forget G = proj (constF (W := W) T) G := rfl

instance : (toGrothendieck T G).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨u, a, b⟩ := f
    obtain ⟨u', a', b'⟩ := g
    obtain ⟨rfl, h⟩ := Grothendieck.Hom.mk.inj h
    obtain rfl := eq_of_heq h
    obtain rfl : a = a' := Subsingleton.elim _ _
    rfl

instance : (toGrothendieck T G).Full where
  map_surjective {X Y} f := by
    refine ⟨⟨f.base, eqToHom (@Subsingleton.elim (T : Type u₁) _ _ _), f.fiber⟩, rfl⟩

instance : (toGrothendieck T G).EssSurj where
  mem_essImage Y := ⟨⟨Y.base, (default : T), Y.fiber⟩, ⟨Iso.refl _⟩⟩

/-- **The covariant special case `F = *` of `𝒬(F, W, G)` is the ordinary Grothendieck
construction.** -/
instance toGrothendieck_isEquivalence : (toGrothendieck T G).IsEquivalence where

end Special

/-! ### The simplicial category of lift grids -/

section Lifts

variable {W : Type u} [Category.{v} W] {Q : Type u₁} [Category.{v₁} Q] (π : Q ⥤ W)

/-- The restriction `𝓛_n(π) ⥤ 𝓛_{n'}(π)` along `θ : [n'] ⟶ [n]`, on all summands. -/
def liftGridRestrict {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    liftGrid π n ⥤ liftGrid π n' :=
  Sigma.desc fun c => liftRestrict π θ c ⋙ Sigma.incl (restr θ c)

lemma liftGridRestrict_id (n : ℕ) :
    liftGridRestrict π (𝟙 (SimplexCategory.mk n)) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨c, X⟩ ⟨_, Y⟩ ⟨f⟩
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  rfl

lemma liftGridRestrict_comp {n n' n'' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (θ' : SimplexCategory.mk n'' ⟶ SimplexCategory.mk n') :
    liftGridRestrict π (θ' ≫ θ) = liftGridRestrict π θ ⋙ liftGridRestrict π θ' := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨c, X⟩ ⟨_, Y⟩ ⟨f⟩
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  rfl

/-- **The simplicial category `𝓛_•(π)`**: `[n] ↦ 𝓛_n(π)`, with restriction and repetition of
chains as operators. -/
def liftGridCat : SimplexCategoryᵒᵖ ⥤ Cat.{max u v u₁ v₁, max u v u₁ v₁} where
  obj n := Cat.of (liftGrid π n.unop.len)
  map θ := (liftGridRestrict π θ.unop).toCatHom
  map_id n := by
    apply Cat.Hom.ext
    exact liftGridRestrict_id π n.unop.len
  map_comp θ θ' := by
    apply Cat.Hom.ext
    exact liftGridRestrict_comp π θ.unop θ'.unop

/-- **The bisimplicial set `D_{n,m} = N 𝓛_n(π)_m`.** -/
def liftGridBisimplicial : SimplexCategoryᵒᵖ ⥤ SSet.{max u v u₁ v₁} :=
  liftGridCat π ⋙ nerveFunctor

lemma liftGridBisimplicial_obj (n : SimplexCategoryᵒᵖ) :
    (liftGridBisimplicial π).obj n = nerve (liftGrid π n.unop.len) := rfl

end Lifts

/-! ### Chains in a disjoint union of categories -/

namespace SigmaChain

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)]

lemma fst_eq {X Y : Σ i, C i} (f : X ⟶ Y) : X.1 = Y.1 := by cases f; rfl

/-- An object of `Σ C` lying over `i`, as an object of `C i`. -/
def fiberObj (i : I) : ∀ Z : Σ i, C i, Z.1 = i → C i
  | ⟨_, z⟩, rfl => z

/-- A morphism of `Σ C` between objects over `i`, as a morphism of `C i`. -/
def fiberHom (i : I) : ∀ {Z Z' : Σ i, C i} (_ : Z ⟶ Z') (h : Z.1 = i) (h' : Z'.1 = i),
    fiberObj i Z h ⟶ fiberObj i Z' h'
  | _, _, Sigma.SigmaHom.mk g, rfl, rfl => g

lemma fiberHom_id (i : I) : ∀ (Z : Σ i, C i) (h : Z.1 = i), fiberHom i (𝟙 Z) h h = 𝟙 _
  | ⟨_, _⟩, rfl => rfl

lemma fiberHom_comp (i : I) : ∀ {Z Z' Z'' : Σ i, C i} (f : Z ⟶ Z') (g : Z' ⟶ Z'')
    (h : Z.1 = i) (h' : Z'.1 = i) (h'' : Z''.1 = i),
    fiberHom i (f ≫ g) h h'' = fiberHom i f h h' ≫ fiberHom i g h' h''
  | _, _, _, Sigma.SigmaHom.mk _, Sigma.SigmaHom.mk _, rfl, rfl, rfl => rfl

omit [∀ i, Category (C i)] in
lemma incl_fiberObj (i : I) : ∀ (Z : Σ i, C i) (h : Z.1 = i), (⟨i, fiberObj i Z h⟩ : Σ i, C i) = Z
  | ⟨_, _⟩, rfl => rfl

lemma incl_fiberHom (i : I) : ∀ {Z Z' : Σ i, C i} (f : Z ⟶ Z') (h : Z.1 = i) (h' : Z'.1 = i),
    (Sigma.incl i).map (fiberHom i f h h') =
      eqToHom (incl_fiberObj i Z h) ≫ f ≫ eqToHom (incl_fiberObj i Z' h').symm
  | _, _, Sigma.SigmaHom.mk _, rfl, rfl => by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    rfl

variable {m : ℕ}

lemma chain_fst (X : ComposableArrows (Σ i, C i) m) (k : Fin (m + 1)) :
    (X.obj k).1 = (X.obj 0).1 :=
  (fst_eq (X.map (homOfLE (Fin.zero_le k)))).symm

/-- The chain in the summand of its initial vertex. -/
def toFiber (X : ComposableArrows (Σ i, C i) m) : ComposableArrows (C (X.obj 0).1) m where
  obj k := fiberObj _ (X.obj k) (chain_fst X k)
  map f := fiberHom _ (X.map f) _ _
  map_id k := by rw [X.map_id, fiberHom_id]
  map_comp f g := by rw [X.map_comp, fiberHom_comp]

/-- **Chains in a disjoint union of categories are chains in one summand**:
`N(Σ_i C_i)_m ≃ Σ_i N(C_i)_m`. -/
def equiv (m : ℕ) : ComposableArrows (Σ i, C i) m ≃ Σ i, ComposableArrows (C i) m where
  toFun X := ⟨_, toFiber X⟩
  invFun Y := Y.2 ⋙ Sigma.incl Y.1
  left_inv X := by
    refine CategoryTheory.Functor.ext (fun k => incl_fiberObj _ _ _) (fun k l f => ?_)
    exact incl_fiberHom _ (X.map f) _ _
  right_inv := by
    rintro ⟨i, Y⟩
    rfl

end SigmaChain

end StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided
