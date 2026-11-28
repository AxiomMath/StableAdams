


module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Lifting

@[expose] public section

/-!
# Direct colimits and inverse limits of lifting classes

For a Reedy category whose inverse maps are all identities (a direct category with `ℕ`-degrees),
if every relative latching map of `f : X → Y` lifts on the left against `p`, then so does
`colim f`. Dually for inverse categories and limits. These follow from Reedy lifting and the
adjunctions `colim ⊣ const ⊣ lim`: for a direct category all matching objects are terminal, so the
relative matching map of a constant map `p` is `p` itself.

The latching and matching index categories of an ordinary Reedy category are direct, resp.
inverse, with the induced degrees.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

section Direct

variable {D : Type u} [SmallCategory D] {W₁ W₂ : MorphismProperty D}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (rD : ReedyStructure W₁ W₂ ℕ)
  (hW₁ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), W₁ f → MorphismProperty.identities D f)
  (hW₂ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), W₂ f → MorphismProperty.identities D f)

include hW₁ in
lemma isEmpty_matchObj (x : D) : IsEmpty (MatchObj W₁ x) := ⟨fun b => b.ne (hW₁ _ b.inv)⟩

include hW₂ in
lemma isEmpty_latchObj (x : D) : IsEmpty (LatchObj W₂ x) := ⟨fun a => a.ne (hW₂ _ a.dir)⟩

include hW₁ in
lemma isIso_matchingMap {n : ℕ} {x : D} (hx : rD.deg x ≤ n) {H H' : (lt rD n).FullSubcategory ⥤ C}
    (α : H ⟶ H') : IsIso (matchingMap rD α hx) := by
  have := isEmpty_matchObj hW₁ x
  have : ∀ b, IsIso ((Functor.whiskerLeft (matchDiag rD hx) α).app b) := fun b => isEmptyElim b
  have : IsIso (Functor.whiskerLeft (matchDiag rD hx) α) := NatIso.isIso_of_isIso_app _
  unfold matchingMap
  infer_instance

include hW₂ in
lemma isIso_latchingMap {n : ℕ} {x : D} (hx : rD.deg x ≤ n) {H H' : (lt rD n).FullSubcategory ⥤ C}
    (α : H ⟶ H') : IsIso (latchingMap rD α hx) := by
  have := isEmpty_latchObj hW₂ x
  have : ∀ a, IsIso ((Functor.whiskerLeft (latchDiag rD hx) α).app a) := fun a => isEmptyElim a
  have : IsIso (Functor.whiskerLeft (latchDiag rD hx) α) := NatIso.isIso_of_isIso_app _
  unfold latchingMap
  infer_instance

include hW₁ in
/-- In a direct category the relative matching map of a constant map `p` is `p`. -/
lemma hasLiftingProperty_relMatch_const {A B : C} (p : A ⟶ B) {X Y : C} (i : X ⟶ Y)
    [HasLiftingProperty i p] (x : D) :
    HasLiftingProperty i (relMatch rD ((Functor.const D).map p) x) := by
  have := isIso_matchingMap rD hW₁ (le_refl (rD.deg x))
    (Functor.whiskerLeft (lt rD (rD.deg x)).ι ((Functor.const D).map p))
  refine (HasLiftingProperty.iff_of_arrow_iso_right i
    (Arrow.isoMk (f := Arrow.mk (relMatch rD ((Functor.const D).map p) x)) (g := Arrow.mk p)
      (Iso.refl A) (asIso (pullback.fst (matchMap rD ((Functor.const D).obj B) x)
      (matchFMap rD ((Functor.const D).map p) x))) ?_)).2 inferInstance
  change 𝟙 _ ≫ p = relMatch rD ((Functor.const D).map p) x ≫ pullback.fst _ _
  rw [Category.id_comp, relMatch_fst]
  rfl

include hW₂ in
/-- In an inverse category the relative latching map of a constant map `i` is `i`. -/
lemma hasLiftingProperty_relLatch_const {X Y : C} (i : X ⟶ Y) {A B : C} (p : A ⟶ B)
    [HasLiftingProperty i p] (x : D) :
    HasLiftingProperty (relLatch rD ((Functor.const D).map i) x) p := by
  have := isIso_latchingMap rD hW₂ (le_refl (rD.deg x))
    (Functor.whiskerLeft (lt rD (rD.deg x)).ι ((Functor.const D).map i))
  refine (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk (f := Arrow.mk i) (g := Arrow.mk (relLatch rD ((Functor.const D).map i) x))
      (asIso (pushout.inl (latchMap rD ((Functor.const D).obj X) x)
      (latchFMap rD ((Functor.const D).map i) x))) (Iso.refl Y) ?_) p).1 inferInstance
  change pushout.inl _ _ ≫ relLatch rD ((Functor.const D).map i) x = i ≫ 𝟙 _
  rw [Category.comp_id, inl_relLatch]
  rfl

include hW₁ in
/-- **Direct colimits preserve left lifting.** If every relative latching map of `f` lifts on the
left against `p`, then `colim f` lifts on the left against `p`. -/
theorem hasLiftingProperty_colimMap {X Y : D ⥤ C} (f : X ⟶ Y) {A B : C} (p : A ⟶ B)
    (h : ∀ x, HasLiftingProperty (relLatch rD f x) p) : HasLiftingProperty (colimMap f) p := by
  have key : HasLiftingProperty f ((Functor.const D).map p) :=
    hasLiftingProperty_of_rel rD f _ fun x => by
      have := h x
      exact hasLiftingProperty_relMatch_const rD hW₁ p _ x
  exact (colimConstAdj.hasLiftingProperty_iff f p).2 key

include hW₂ in
/-- **Inverse limits preserve right lifting.** If `i` lifts on the left against every relative
matching map of `f`, then it lifts on the left against `lim f`. -/
theorem hasLiftingProperty_limMap {X Y : D ⥤ C} (f : X ⟶ Y) {A B : C} (i : A ⟶ B)
    (h : ∀ x, HasLiftingProperty i (relMatch rD f x)) : HasLiftingProperty i (limMap f) := by
  have key : HasLiftingProperty ((Functor.const D).map i) f :=
    hasLiftingProperty_of_rel rD _ f fun x => by
      have := h x
      exact hasLiftingProperty_relLatch_const rD hW₂ i _ x
  exact (constLimAdj.hasLiftingProperty_iff i f).1 key

end Direct

section Index

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ) (x : R)

variable {x} in
lemma LatchObj.identities_of_hom {a b : LatchObj W₂ x} {g : a ⟶ b}
    (h : MorphismProperty.identities R g.hom) : MorphismProperty.identities _ g := by
  rcases a with ⟨s, ah, ad, an⟩
  rcases b with ⟨t, bh, bd, bn⟩
  rcases g with ⟨g, gd, gw⟩
  dsimp only at h gw
  cases h
  rw [Category.id_comp] at gw
  subst gw
  exact MorphismProperty.ofHoms.mk _

variable {x} in
lemma LatchObj.hom_identities {a b : LatchObj W₂ x} {g : a ⟶ b}
    (h : MorphismProperty.identities _ g) : MorphismProperty.identities R g.hom := by
  cases h; exact MorphismProperty.ofHoms.mk _

variable {x} in
lemma MatchObj.identities_of_hom {a b : MatchObj W₁ x} {g : a ⟶ b}
    (h : MorphismProperty.identities R g.hom) : MorphismProperty.identities _ g := by
  rcases a with ⟨s, ah, ad, an⟩
  rcases b with ⟨t, bh, bd, bn⟩
  rcases g with ⟨g, gd, gw⟩
  dsimp only at h gw
  cases h
  rw [Category.comp_id] at gw
  subst gw
  exact MorphismProperty.ofHoms.mk _

variable {x} in
lemma MatchObj.hom_identities {a b : MatchObj W₁ x} {g : a ⟶ b}
    (h : MorphismProperty.identities _ g) : MorphismProperty.identities R g.hom := by
  cases h; exact MorphismProperty.ofHoms.mk _

/-- **The latching index is direct**: degree `deg s` for `a : s → x`, every arrow direct. -/
def latchReedy : ReedyStructure (MorphismProperty.identities (LatchObj W₂ x)) ⊤ ℕ where
  deg a := r.deg a.src
  lt₁ _ hf hf' := absurd hf hf'
  lt₂ f _ hf' := r.lt₂ f.hom f.dir fun h => hf' (LatchObj.identities_of_hom h)
  nonempty_unique f := ⟨{
    default := ⟨_, 𝟙 _, f, Category.id_comp _, MorphismProperty.ofHoms.mk _, trivial⟩
    uniq := fun fac => by
      rcases fac with ⟨Z, i, p, fac, hi, hp⟩
      cases hi
      rw [Category.id_comp] at fac
      subst fac
      rfl }⟩

/-- **The matching index is inverse**: degree `deg t` for `b : x → t`, every arrow inverse. -/
def matchReedy : ReedyStructure ⊤ (MorphismProperty.identities (MatchObj W₁ x)) ℕ where
  deg b := r.deg b.tgt
  lt₁ f _ hf' := r.lt₁ f.hom f.inv fun h => hf' (MatchObj.identities_of_hom h)
  lt₂ _ hf hf' := absurd hf hf'
  nonempty_unique f := ⟨{
    default := ⟨_, f, 𝟙 _, Category.comp_id _, trivial, MorphismProperty.ofHoms.mk _⟩
    uniq := fun fac => by
      rcases fac with ⟨Z, i, p, fac, hi, hp⟩
      cases hp
      rw [Category.comp_id] at fac
      subst fac
      rfl }⟩

end Index

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
