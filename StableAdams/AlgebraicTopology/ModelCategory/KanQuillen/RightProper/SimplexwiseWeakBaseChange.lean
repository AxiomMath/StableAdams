module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.SimplexwiseWeakGluing
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.SimplexwiseWeak
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplexwise weak maps under arbitrary base change: the skeletal induction

The `d`-skeleton of `T` is obtained from the `(d-1)`-skeleton by attaching a coproduct of copies of `Δ[d]`
along their boundaries (`SSet.relativeCellComplexOfMono.isPushout`), and `T` is the sequential union of its
skeleta. Boundaries have dimension `< d`, so by induction on `d` every map from a skeleton, from a
boundary and finally from `T` itself is a good base.
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

namespace SxBaseU

open SSet StableAdams.GammaSpaceHomotopyTheory relativeCellComplexOfMono

variable {S E E' : SSet.{u}} {p : E ⟶ S} {p' : E' ⟶ S} (f : E ⟶ E') (hf : f ≫ p' = p)

/-- The empty subcomplex is initial. -/
noncomputable def botIsInitial (T : SSet.{u}) : IsInitial ((⊥ : T.Subcomplex) : SSet.{u}) :=
  IsInitial.ofUniqueHom (fun Y => { app := fun U => ↾fun x => (MapOver.bot_empty x).elim
                                    naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x =>
                                      (MapOver.bot_empty x).elim })
    (fun Y m => NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => (MapOver.bot_empty x).elim))

/-- Empty bases are good. -/
theorem good_of_isInitial {T : SSet.{u}} (hT : IsInitial T) (g : T ⟶ S) : Good f hf g := by
  let c : Cofan (fun _ : PEmpty.{u+1} => T) := Cofan.mk T (fun k => k.elim)
  have hc : IsColimit c := Cofan.IsColimit.mk c (fun s => hT.to s.pt) (fun _ k => k.elim)
    (fun _ _ _ => hT.hom_ext _ _)
  exact good_of_cofan f hf hc g fun k => k.elim

/-- The skeleta of `T`. -/
abbrev sk (T : SSet.{u}) (d : ℕ) : T.Subcomplex := skeletonOfMono (⊥ : T.Subcomplex).ι d

lemma good_sub_bot {T : SSet.{u}} (g : T ⟶ S) : ∀ A : T.Subcomplex, A = ⊥ → Good f hf (A.ι ≫ g) := by
  rintro A rfl
  exact good_of_isInitial f hf (botIsInitial T) _

lemma good_sub_top {T : SSet.{u}} (g : T ⟶ S) : ∀ A : T.Subcomplex, A = ⊤ → Good f hf (A.ι ≫ g) → Good f hf g := by
  rintro A rfl h
  exact good_of_iso f hf (Subcomplex.topIso T) g h

/-- The boundary is its own `d`-skeleton. -/
lemma sk_boundary (d : ℕ) : sk (∂Δ[d] : SSet.{u}) d = ⊤ := by
  rw [eq_top_iff, Subcomplex.le_iff_contains_nonDegenerate]
  intro n x _
  rw [skeletonOfMono_obj_eq_top _ (dim_lt_of_nonDegenerate _ x d)]
  trivial

variable (hsx : Sx.IsSxWeak p p' f hf)

include hsx in
/-- **The skeletal induction.** -/
theorem good_sk : ∀ (d : ℕ) (T : SSet.{u}) (g : T ⟶ S), Good f hf ((sk T d).ι ≫ g) := by
  intro d
  induction d with
  | zero =>
    intro T g
    refine good_sub_bot f hf g _ ?_
    rw [sk, skeletonOfMono_zero]
    exact Subfunctor.range_ι _
  | succ d ih =>
    intro T g
    have hQ : ∀ g' : (∂Δ[d] : SSet.{u}) ⟶ S, Good f hf g' := fun g' =>
      good_sub_top f hf g' _ (sk_boundary d) (ih _ g')
    let i := (⊥ : T.Subcomplex).ι
    have sq := (isPushout i d).flip
    have hr : r i d ≫ (sk T (d + 1)).ι = (sk T d).ι := Subcomplex.homOfLE_ι _
    refine good_of_isPushout f hf sq ((sk T (d + 1)).ι ≫ g) ?_ ?_ ?_
    · refine good_of_cofan f hf (coproductIsCoproduct (fun _ : Cell i d => (∂Δ[d] : SSet.{u}))) _ fun k => ?_
      exact hQ _
    · refine good_of_cofan f hf (coproductIsCoproduct (fun _ : Cell i d => (Δ[d] : SSet.{u}))) _ fun k => ?_
      exact hsx d _
    · rw [← Category.assoc, hr]
      exact ih T g

include hsx in
/-- **Every base is good.** -/
theorem good_all {T : SSet.{u}} (g : T ⟶ S) : Good f hf g := by
  let i := (⊥ : T.Subcomplex).ι
  let C := relativeCellComplexOfMono i
  refine good_of_seq f hf (c := Cocone.mk T C.incl) C.isColimit (fun n => ?_) g (fun n => ?_)
  · exact Subcomplex.mono_homOfLE ((skeletonOfMono i).monotone (Nat.le_succ n))
  · exact good_sk f hf hsx n T g

end SxBaseU

open SxBaseU in
/-- **Simplexwise weak maps remain weak under every simplicial base change.** Let `f : E → E'` be a map over a
simplicial set `S` whose pullback over every simplex `Δ[n] → S` (degenerate ones included) is a Kan–Quillen
weak equivalence. Then for every `T → S` the pullback `E ×_S T → E' ×_S T` is weak. In particular every
`W_sx` map over `N B` belongs to `W_L`: each `L_B f (b)` is the pullback over `N(B/b) → N B`. -/
theorem simplexwise_weak_maps_under_arbitrary_base_change :
    (∀ {S E E' : SSet.{u}} {p : E ⟶ S} {p' : E' ⟶ S} (f : E ⟶ E') (hf : f ≫ p' = p), Sx.IsSxWeak p p' f hf →
      ∀ {T : SSet.{u}} (g : T ⟶ S), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
        (pullback.map p g p' g f (𝟙 T) (𝟙 S) (by rw [Category.comp_id, hf]) (by simp))) ∧
    (∀ {B : Type u} [SmallCategory B] {E E' : SSet.{u}} {p : E ⟶ nerve B} {p' : E' ⟶ nerve B} (f : E ⟶ E')
      (hf : f ≫ p' = p), Sx.IsSxWeak p p' f hf → CommaRect.IsWL p p' f hf) :=
  ⟨fun f hf hsx _ g => good_all f hf hsx g, fun f hf hsx b => good_all f hf hsx (CommaRect.fgt b)⟩

end StableAdams.SectionedFibrationClassification.Univ
