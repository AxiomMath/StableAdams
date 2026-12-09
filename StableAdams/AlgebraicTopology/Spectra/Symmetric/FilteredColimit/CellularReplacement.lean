/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.CellAttachmentColimit
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Functor.OfSequence
import Aesop.Main
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The `ω`-step cellular replacement over the terminal object

For a family `f i : A i ⟶ B i` in a category with a terminal object, pushouts, the coproducts of the small
object construction and sequential colimits:

* `ιFunctorObj_llp`: one-step cell attachments have the left lifting property against `(ofHoms f)`-injectives;
* `omega_llp`: the first coprojection of a sequential colimit whose transitions are in `P.llp` is in `P.llp`
  (Mathlib `hasLiftingProperty_ι_app_bot`);
* `T f n`, `L f n`, `ν f n`, `seqF f`: the iterated one-step attachments `X ↦ X → X₁ → X₂ → ⋯` relative to
  `X ⟶ ⊤`, functorially in `X`; **`Q f = colim_n Xₙ`** and its unit **`u f : 𝟭 ⟶ Q f`**;
* **`u_llp`**: every `(u f).app X` is in `(ofHoms f).rlp.llp`;
* **`Q_rlp`**: if every `A i` is finitely presentable, `Q f X ⟶ ⊤` is `(ofHoms f)`-injective.
-/

open CategoryTheory Limits MorphismProperty

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalPicardGroup.FilteredStable

universe w v u

variable {C : Type u} [Category.{v} C] {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i)

section OneStep

variable [HasPushouts C]
  [∀ {X S : C} (πX : X ⟶ S), HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f πX)) C]
  {X S : C} (πX : X ⟶ S) {P R : C} {p : P ⟶ R} (hp : (ofHoms f).rlp p) {t : X ⟶ P}
  {b : SmallObject.functorObj f πX ⟶ R} (w : t ≫ p = SmallObject.ιFunctorObj f πX ≫ b)

include w in
lemma oneCell_w (x : SmallObject.FunctorObjIndex f πX) :
    (x.t ≫ t) ≫ p = f x.i ≫ Sigma.ι (SmallObject.functorObjTgtFamily f πX) x ≫
      SmallObject.ρFunctorObj f πX ≫ b := by
  rw [Category.assoc, w, ← Category.assoc, ← x.comm]; simp only [Category.assoc]

/-- The lift for a single cell attachment. -/
def oneLift : SmallObject.functorObj f πX ⟶ P :=
  pushout.desc t (Sigma.desc fun x => liftOf f hp x.i (x.t ≫ t)
      (Sigma.ι (SmallObject.functorObjTgtFamily f πX) x ≫ SmallObject.ρFunctorObj f πX ≫ b)
      (oneCell_w f πX w x)) (by
    apply Sigma.hom_ext; intro x
    simp only [Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_desc]
    exact (liftOf_fac_left f hp _ _ _ _).symm)

end OneStep

/-- **One-step cell attachments have the left lifting property.** -/
theorem ιFunctorObj_llp [HasPushouts C]
    [∀ {X S : C} (πX : X ⟶ S), HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f πX)) C]
    {X S : C} (πX : X ⟶ S) : (ofHoms f).rlp.llp (SmallObject.ιFunctorObj f πX) := by
  intro P R p hp
  refine ⟨fun {t b} sq => ⟨⟨⟨oneLift f πX hp sq.w, pushout.inl_desc _ _ _, ?_⟩⟩⟩⟩
  apply pushout.hom_ext
  · rw [oneLift, pushout.inl_desc_assoc]; exact sq.w
  · apply Sigma.hom_ext; intro x
    rw [oneLift, pushout.inr_desc_assoc, Sigma.ι_desc_assoc, liftOf_fac_right]

/-- **The first coprojection of a sequential colimit of left-lifting maps lifts.** -/
theorem omega_llp (P : MorphismProperty C) (F : ℕ ⥤ C) [HasColimit F]
    (h : ∀ n, P.llp (F.map (homOfLE (Nat.le_succ n)))) : P.llp (colimit.ι F 0) := by
  intro X Y p hp
  exact HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot (colimit.isColimit F)
    (fun j _ => h j p hp)

section Repl

variable [HasTerminal C] [HasPushouts C]
  [∀ {X S : C} (πX : X ⟶ S), HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f πX)) C]

/-- `X ↦ (X ⟶ ⊤)`. -/
@[simps]
def tArr : C ⥤ Arrow C where
  obj X := Arrow.mk (terminal.from X)
  map g := Arrow.homMk g (𝟙 _) (terminal.hom_ext _ _)

/-- The iterated one-step attachments relative to the terminal object. -/
def T : ℕ → (C ⥤ Arrow C)
  | 0 => tArr
  | n + 1 => T n ⋙ SmallObject.functor f

/-- The `n`-th stage `X ↦ Xₙ`. -/
abbrev L (n : ℕ) : C ⥤ C := T f n ⋙ Arrow.leftFunc

/-- The `n`-th transition `Xₙ ⟶ Xₙ₊₁`, a one-step cell attachment. -/
def ν (n : ℕ) : L f n ⟶ L f (n + 1) :=
  Functor.whiskerRight (Functor.whiskerLeft (T f n) (SmallObject.ε f)) Arrow.leftFunc

lemma ν_app (n : ℕ) (X : C) : (ν f n).app X = SmallObject.ιFunctorObj f ((T f n).obj X).hom := rfl

lemma T_right : ∀ (n : ℕ) (X : C), ((T f n).obj X).right = ⊤_ C
  | 0, _ => rfl
  | n + 1, X => T_right n X

/-- The stages as a sequence of functors. -/
def seqF : ℕ ⥤ (C ⥤ C) := Functor.ofSequence (ν f)

lemma seqF_map_succ (n : ℕ) (X : C) :
    ((seqF f).flip.obj X).map (homOfLE (Nat.le_succ n)) = (ν f n).app X := by
  change ((Functor.ofSequence (ν f)).map (homOfLE (Nat.le_succ n))).app X = _
  rw [Functor.ofSequence_map_homOfLE_succ]

variable [HasColimitsOfShape ℕ C]

/-- **The `ω`-step cellular replacement** `Q X = colim_n Xₙ`. -/
def Q : C ⥤ C := (seqF f).flip ⋙ colim

/-- Its unit `X ⟶ Q X`. -/
def u : 𝟭 C ⟶ Q f where
  app X := colimit.ι ((seqF f).flip.obj X) 0
  naturality _ _ g := (colimit.ι_map ((seqF f).flip.map g) 0).symm

lemma u_app (X : C) : (u f).app X = colimit.ι ((seqF f).flip.obj X) 0 := rfl

/-- **The unit is a transfinite composite of cell attachments.** -/
theorem u_llp (X : C) : (ofHoms f).rlp.llp ((u f).app X) :=
  omega_llp _ _ fun n => by rw [seqF_map_succ]; exact ιFunctorObj_llp f _

attribute [local instance] Cardinal.fact_isRegular_aleph0

local instance : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
  (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance

/-- **The replacement is `(ofHoms f)`-fibrant** when the sources of `f` are finitely presentable. -/
theorem Q_rlp [∀ i, IsFinitelyPresentable.{0} (A i)] (X : C) :
    (ofHoms f).rlp (terminal.from ((Q f).obj X)) := by
  intro A' B' g hg
  induction hg with
  | mk i =>
    refine ⟨fun {t b} _ => ?_⟩
    obtain ⟨n, t', ht'⟩ := IsCardinalPresentable.exists_hom_of_isColimit
      Cardinal.aleph0 (colimit.isColimit ((seqF f).flip.obj X)) t
    change t' ≫ colimit.ι ((seqF f).flip.obj X) n = t at ht'
    have hT : IsTerminal ((T f n).obj X).right := (T_right f n X) ▸ terminalIsTerminal
    have sq' : CommSq t' (f i) ((T f n).obj X).hom (hT.from (B i)) := ⟨hT.hom_ext _ _⟩
    obtain ⟨l, hl, -⟩ := SmallObject.ιFunctorObj_extension f t' (hT.from (B i)) sq'
    refine ⟨⟨⟨l ≫ colimit.ι ((seqF f).flip.obj X) (n + 1), ?_, terminal.hom_ext _ _⟩⟩⟩
    rw [← Category.assoc, hl, Category.assoc, ← ν_app, ← seqF_map_succ, colimit.w, ht']

end Repl

end StableAdams.PLocalPicardGroup.FilteredStable
