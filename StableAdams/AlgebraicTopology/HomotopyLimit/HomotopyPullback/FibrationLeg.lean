module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.KanTower
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.PullbackWeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak comparison of pullbacks with one fibration leg

A map of spans `A → C ← D` of simplicial sets with `C` Kan, objectwise weak, induces a weak map of the
actual pullbacks provided the right leg of each span is a Kan fibration.

* When both legs are Kan fibrations, the cospans are Reedy fibrant for the inverse Reedy structure
  on the cospan shape (central object of degree `0`, outer objects of degree `1`), and the claim is
  `weak_limMap_of_inverse`.
* In general, factor the left leg as an anodyne map followed by a Kan fibration; the comparison
  `A ×_C D → A₁ ×_C D` is the base change of the anodyne map along a Kan fibration, hence weak by
  right properness, and two-out-of-three concludes.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite

namespace StableAdams.SectionedFibrationClassification

namespace KanLim

universe u

open Reedy StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

/-! ### The inverse Reedy structure on the cospan shape -/

lemma asSmall_cospan_hom_ext {X Y : AsSmall.{u} WalkingCospan} (f g : X ⟶ Y) : f = g :=
  ULift.ext (Subsingleton.elim _ _)

/-- Degree on the cospan shape: `0` at the centre, `1` on the two outer objects. -/
def spanDeg (x : AsSmall.{u} WalkingCospan) : ℕ := Option.elim (ULift.down x) 0 (fun _ => 1)

lemma spanDeg_lt ⦃X Y : AsSmall.{u} WalkingCospan⦄ (f : X ⟶ Y)
    (hf : ¬ MorphismProperty.identities _ f) : spanDeg Y < spanDeg X := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨g⟩ := f
  change WidePullbackShape.Hom X Y at g
  cases g with
  | id =>
    exact (hf (show MorphismProperty.identities _ (𝟙 (AsSmall.up.obj X : AsSmall.{u} WalkingCospan)) from
      MorphismProperty.ofHoms.mk _)).elim
  | term j =>
    change 0 < 1
    omega

/-- The inverse Reedy structure on the cospan shape. -/
def spanReedy : ReedyStructure (⊤ : MorphismProperty (AsSmall.{u} WalkingCospan))
    (MorphismProperty.identities _) ℕ :=
  inverseReedy spanDeg spanDeg_lt

lemma eq_one_of_spanDeg {y : AsSmall.{u} WalkingCospan} (h : spanDeg y < 1) :
    y = AsSmall.up.obj WalkingCospan.one := by
  obtain ⟨y⟩ := y
  cases y with
  | none => rfl
  | some j =>
    change 1 < 1 at h
    omega

/-- The unique matching arrow out of an outer object. -/
def spanB₀ (j : WalkingPair) :
    MatchObj (⊤ : MorphismProperty (AsSmall.{u} WalkingCospan))
      (AsSmall.up.obj (some j : WalkingCospan)) :=
  ⟨AsSmall.up.obj WalkingCospan.one, AsSmall.up.map (WidePullbackShape.Hom.term j), trivial,
    fun h => by
      have key : ∀ {a b : AsSmall.{u} WalkingCospan} (g : a ⟶ b), MorphismProperty.identities _ g →
          spanDeg a = spanDeg b := by
        rintro a b g ⟨_⟩; rfl
      have := key _ h
      change 1 = 0 at this
      omega⟩

/-- The outer matching arrow is initial in its matching index. -/
noncomputable def isInitialSpanB₀ (j : WalkingPair) : IsInitial (spanB₀.{u} j) :=
  IsInitial.ofUniqueHom
    (fun b => ⟨eqToHom (eq_one_of_spanDeg (by
        have := b.deg_lt (r := spanReedy.{u})
        change spanDeg b.tgt < 1 at this
        exact this)).symm, trivial, asSmall_cospan_hom_ext _ _⟩)
    (fun _ _ => MatchObj.hom_ext (asSmall_cospan_hom_ext _ _))

lemma isEmpty_spanMatch_one :
    IsEmpty (MatchObj (⊤ : MorphismProperty (AsSmall.{u} WalkingCospan))
      (AsSmall.up.obj WalkingCospan.one)) :=
  ⟨fun b => by
    have := b.deg_lt (r := spanReedy.{u})
    change _ < 0 at this
    omega⟩

section Reedy

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small
  Reedy.hasPullbacks_of_small

lemma isFibrant_cospan {A C D : SSet.{u}} (l : A ⟶ C) (k : D ⟶ C) (hl : J.rlp l) (hk : J.rlp k)
    (hC : SSet.KanComplex C) :
    IsFibrant (C := ReedyDiagram spanReedy.{u} SSet.{u}) (AsSmall.down ⋙ cospan l k) := by
  rw [isFibrant_reedy_iff]
  suffices h : ∀ y : WalkingCospan, J.rlp (relMatch spanReedy.{u}
      (terminal.from (C := ReedyDiagram spanReedy.{u} SSet.{u}) (AsSmall.down ⋙ cospan l k))
      (AsSmall.up.obj y)) by
    rintro ⟨y⟩
    exact h y
  intro y
  cases y with
  | none =>
    have := isEmpty_spanMatch_one.{u}
    exact (J_rlp_relMatch_iff_of_isEmpty (r := spanReedy.{u}) _).2
      ((kanComplex_iff_of_isTerminal _ (isTerminalObjTerminal _ _)).1 hC)
  | some j =>
    refine (J_rlp_relMatch_iff_of_isInitial (r := spanReedy.{u}) (spanB₀ j) (isInitialSpanB₀ j) _
      (isTerminalObjTerminal _ _) (isTerminalObjTerminal _ _)).2 ?_
    cases j
    · exact hl
    · exact hk

end Reedy

/-- **Pullbacks of Kan fibrations over Kan complexes.** A weak map of cospans whose legs are all
Kan fibrations and whose centres are Kan induces a weak map of pullbacks. -/
theorem weak_pullback_map_of_fibrations {A C D A' C' D' : SSet.{u}} (hC : SSet.KanComplex C)
    (hC' : SSet.KanComplex C') (l : A ⟶ C) (k : D ⟶ C) (l' : A' ⟶ C') (k' : D' ⟶ C')
    (hl : J.rlp l) (hk : J.rlp k) (hl' : J.rlp l') (hk' : J.rlp k')
    (a : A ⟶ A') (c : C ⟶ C') (d : D ⟶ D') (w₁ : l ≫ c = a ≫ l') (w₂ : k ≫ c = d ≫ k')
    (ha : SSetW.IsWeakEquivalence a) (hc : SSetW.IsWeakEquivalence c)
    (hd : SSetW.IsWeakEquivalence d) :
    SSetW.IsWeakEquivalence (pullback.map l k l' k' a d c w₁ w₂) := by
  let φ : cospan l k ⟶ cospan l' k' := cospanHomMk c a d w₁ w₂
  have e : pullback.map l k l' k' a d c w₁ w₂ = limMap φ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact (limMap_π φ WalkingCospan.left).symm
    · rw [pullback.lift_snd]
      exact (limMap_π φ WalkingCospan.right).symm
  rw [e]
  have : (AsSmall.down : AsSmall.{u} WalkingCospan ⥤ WalkingCospan).IsLeftAdjoint :=
    (AsSmall.equiv (C := WalkingCospan) :
      WalkingCospan ≌ AsSmall.{u} WalkingCospan).symm.toAdjunction.isLeftAdjoint
  refine (weak_limMap_iff_whiskerLeft (J := WalkingCospan) (K := AsSmall.{u} WalkingCospan)
    AsSmall.down φ).2 ?_
  have := isFibrant_cospan l k hl hk hC
  have := isFibrant_cospan l' k' hl' hk' hC'
  refine weak_limMap_of_inverse (r := spanReedy.{u}) (isInverse_inverseReedy _ _)
    (F := AsSmall.down ⋙ cospan l k) (G := AsSmall.down ⋙ cospan l' k')
    (Functor.whiskerLeft AsSmall.down φ) ?_
  rintro ⟨y⟩
  cases y with
  | none => exact hc
  | some j =>
    cases j
    · exact ha
    · exact hd

/-- Replacing the left leg: `A ×_C D → Z ×_C D` is weak when `A → Z` is weak and `D → C` is a Kan
fibration (right properness). -/
lemma weak_pullback_map_left {A Z C D : SSet.{u}} (l : A ⟶ C) (j : A ⟶ Z) (q : Z ⟶ C)
    (k : D ⟶ C) (hfac : j ≫ q = l) (hk : J.rlp k) (hj : SSetW.IsWeakEquivalence j) :
    SSetW.IsWeakEquivalence
      (pullback.map l k q k j (𝟙 D) (𝟙 C) (by rw [Category.comp_id, hfac]) (by simp)) := by
  have hfib : Fibration (pullback.fst q k) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (J.rlp.of_isPullback (IsPullback.of_hasPullback q k).flip hk)
  have e1 : pullback.map l k q k j (𝟙 D) (𝟙 C) (by rw [Category.comp_id, hfac]) (by simp) ≫
      pullback.snd q k = pullback.snd l k :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have outer : IsPullback (pullback.map l k q k j (𝟙 D) (𝟙 C) (by rw [Category.comp_id, hfac])
      (by simp) ≫ pullback.snd q k) (pullback.fst l k) k (j ≫ q) := by
    rw [e1, hfac]
    exact (IsPullback.of_hasPullback l k).flip
  have sq := IsPullback.of_right outer (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q k).flip
  exact simplicial_right_properness j (pullback.fst q k) _ _ sq hj

/-- **Pullbacks with one fibration leg.** -/
theorem weak_pullback_map {A C D A' C' D' : SSet.{u}} (hC : SSet.KanComplex C)
    (hC' : SSet.KanComplex C') (l : A ⟶ C) (k : D ⟶ C) (l' : A' ⟶ C') (k' : D' ⟶ C')
    (hk : J.rlp k) (hk' : J.rlp k')
    (a : A ⟶ A') (c : C ⟶ C') (d : D ⟶ D') (w₁ : l ≫ c = a ≫ l') (w₂ : k ≫ c = d ≫ k')
    (ha : SSetW.IsWeakEquivalence a) (hc : SSetW.IsWeakEquivalence c)
    (hd : SSetW.IsWeakEquivalence d) :
    SSetW.IsWeakEquivalence (pullback.map l k l' k' a d c w₁ w₂) := by
  let F := (MorphismProperty.functorialFactorizationData SSet.anodyneExtensions.{u}
    (fibrations SSet.{u})).factorizationData l
  let F' := (MorphismProperty.functorialFactorizationData SSet.anodyneExtensions.{u}
    (fibrations SSet.{u})).factorizationData l'
  have hj : SSetW.IsWeakEquivalence F.i := KanQuillen.anodyneExtensions_le_weakEquivalences _ F.hi
  have hj' : SSetW.IsWeakEquivalence F'.i :=
    KanQuillen.anodyneExtensions_le_weakEquivalences _ F'.hi
  have hq : J.rlp F.p := F.hp
  have hq' : J.rlp F'.p := F'.hp
  have sq : CommSq (a ≫ F'.i) F.i F'.p (F.p ≫ c) :=
    ⟨by rw [Category.assoc, F'.fac, ← w₁, ← Category.assoc, F.fac]⟩
  have : HasLiftingProperty F.i F'.p := F.hi _ F'.hp
  let a₁ := sq.lift
  have ha₁ : SSetW.IsWeakEquivalence a₁ :=
    SSetW.IsWeakEquivalence.of_comp_right hj (by rw [sq.fac_left]; exact ha.comp hj')
  have w₁' : F.p ≫ c = a₁ ≫ F'.p := sq.fac_right.symm
  have hM₁ := weak_pullback_map_of_fibrations hC hC' F.p k F'.p k' hq hk hq' hk' a₁ c d w₁' w₂
    ha₁ hc hd
  have hm := weak_pullback_map_left l F.i F.p k F.fac hk hj
  have hm' := weak_pullback_map_left l' F'.i F'.p k' F'.fac hk' hj'
  refine SSetW.IsWeakEquivalence.of_comp_left hm' ?_
  have e : pullback.map l k l' k' a d c w₁ w₂ ≫
      pullback.map l' k' F'.p k' F'.i (𝟙 D') (𝟙 C') (by rw [Category.comp_id, F'.fac]) (by simp) =
      pullback.map l k F.p k F.i (𝟙 D) (𝟙 C) (by rw [Category.comp_id, F.fac]) (by simp) ≫
      pullback.map F.p k F'.p k' a₁ d c w₁' w₂ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [sq.fac_left]
    · simp only [Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
      erw [pullback.lift_snd_assoc]
      simp
  rw [e]
  exact hm.comp hM₁

end KanLim

end StableAdams.SectionedFibrationClassification
