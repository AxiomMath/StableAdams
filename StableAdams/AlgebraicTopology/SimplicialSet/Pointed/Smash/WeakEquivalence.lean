module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.PushoutProduct
public import Mathlib.CategoryTheory.Adhesive.Over
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KeyFacts
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smashing with a pointed simplicial set preserves weak equivalences

For the Tau Ceti model `PointedSSet = Under Δ[0]` with the smash product as monoidal structure:

* `mono_of_stdSimplex_zero`: every map out of `Δ[0]` is a monomorphism;
* `inr_ptPP_fromPt`: the smash pushout product of `v` with the based inclusion `* ⟶ K` of the
  point restricts along `pushout.inr` to `v ▷ K`, and `v ▷ *` is an isomorphism
  (`isIso_whiskerRight_ptInit`);
* `smash_weak_of_mono`: `v ▷ K` is weak for a weak monomorphism `v` (`ptPP_mono_weak`);
* **`smash_weak`**: `v ▷ K` is weak for EVERY weak based map `v` and every pointed `K`
  (Ken Brown: factor `v` as a monomorphism followed by a trivial fibration, which has a based section).
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty Simplicial

set_option linter.style.haveILetI false

namespace StableAdams.SymmetricMonoidalLocalization.StableMonoid

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp

/-- The based point, the initial pointed simplicial set. -/
abbrev ptInit : PointedSSet.{0} := Under.mk (𝟙 (Δ[0] : SSet.{0}))

/-- The based point is initial. -/
noncomputable def ptInit_isInitial : IsInitial ptInit := Under.mkIdInitial

/-- The based inclusion of the point. -/
noncomputable def fromPt (K : PointedSSet.{0}) : ptInit ⟶ K :=
  Under.homMk K.hom (Category.id_comp _)

/-- Every map out of `Δ[0]` is a monomorphism. -/
lemma mono_of_stdSimplex_zero {X : SSet.{0}} (f : (Δ[0] : SSet.{0}) ⟶ X) : Mono f := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b _
  exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

lemma mono_fromPt_right (K : PointedSSet.{0}) : Mono (fromPt K).right :=
  mono_of_stdSimplex_zero _

instance isIso_whiskerRight_ptInit {B B' : PointedSSet.{0}} (v : B ⟶ B') :
    IsIso (v ▷ ptInit) :=
  isIso_of_isInitial (isInitialTensorLeft B ptInit_isInitial)
    (isInitialTensorLeft B' ptInit_isInitial) _

/-- The pushout product with the point inclusion is the whiskering, after the inverse of the
pushout inclusion. -/
lemma inr_ptPP_fromPt {B B' : PointedSSet.{0}} (v : B ⟶ B') (K : PointedSSet.{0}) :
    pushout.inr (v ▷ ptInit) (B ◁ fromPt K) ≫ ptPP v (fromPt K) = v ▷ K :=
  (ptPPsq v (fromPt K)).inr_ι

/-- **Smashing with `K` preserves weak monomorphisms.** -/
theorem smash_weak_of_mono {B B' : PointedSSet.{0}} (v : B ⟶ B') (hv : Mono v.right)
    (hw : SSetW.IsWeakEquivalence v.right) (K : PointedSSet.{0}) :
    SSetW.IsWeakEquivalence (v ▷ K).right := by
  have H := (ptPP_mono_weak v (fromPt K) hv (mono_fromPt_right K)).2 (Or.inl hw)
  rw [← inr_ptPP_fromPt v K]
  change SSetW.IsWeakEquivalence ((pushout.inr (v ▷ ptInit) (B ◁ fromPt K)).right ≫
    (ptPP v (fromPt K)).right)
  haveI : IsIso (pushout.inr (v ▷ ptInit) (B ◁ fromPt K)).right :=
    (CategoryTheory.Under.forget _).map_isIso (pushout.inr (v ▷ ptInit) (B ◁ fromPt K))
  exact (SSetW.isWeakEquivalence_of_isIso _).comp H

open SSet.modelCategoryQuillen in
/-- **Smashing with a pointed simplicial set preserves all weak equivalences** (Ken Brown). -/
theorem smash_weak {B B' : PointedSSet.{0}} (v : B ⟶ B') (hw : SSetW.IsWeakEquivalence v.right)
    (K : PointedSSet.{0}) : SSetW.IsWeakEquivalence (v ▷ K).right := by
  let fd := MorphismProperty.factorizationData (HomotopicalAlgebra.cofibrations SSet.{0})
    SSet.modelCategoryQuillen.I.rlp v.right
  have hmono : Mono fd.i := fd.hi
  have hpw : SSetW.IsWeakEquivalence fd.p := KanQuillen.rlp_I_le_weakEquivalences _ fd.hp
  have hiw : SSetW.IsWeakEquivalence fd.i :=
    SSetW.IsWeakEquivalence.of_comp_left hpw (by rw [fd.fac]; exact hw)
  let Z : PointedSSet.{0} := Under.mk (B.hom ≫ fd.i)
  let i' : B ⟶ Z := Under.homMk fd.i rfl
  have hp' : Z.hom ≫ fd.p = B'.hom := by
    change (B.hom ≫ fd.i) ≫ fd.p = B'.hom
    rw [Category.assoc, fd.fac, Under.w v]
  let p' : Z ⟶ B' := Under.homMk fd.p hp'
  have hv : v = i' ≫ p' := by
    ext1
    exact fd.fac.symm
  have hl : HasLiftingProperty B'.hom fd.p := by
    have h : (MorphismProperty.monomorphisms SSet.{0}).rlp fd.p := by
      rw [SSet.rlp_monomorphisms]; exact fd.hp
    exact h _ (mono_of_stdSimplex_zero _)
  have sq : CommSq Z.hom B'.hom fd.p (𝟙 B'.right) := ⟨by rw [hp', Category.comp_id]⟩
  let s' : B' ⟶ Z := Under.homMk sq.lift sq.fac_left
  have hsp : s' ≫ p' = 𝟙 B' := by
    ext1
    exact sq.fac_right
  have hsw : SSetW.IsWeakEquivalence s'.right :=
    SSetW.IsWeakEquivalence.of_comp_left hpw
      (by
        have e : s'.right ≫ fd.p = 𝟙 _ := sq.fac_right
        rw [e]
        exact SSetW.isWeakEquivalence_of_isIso _)
  have hsm : Mono s'.right := mono_of_mono_fac sq.fac_right
  have h1 := smash_weak_of_mono i' hmono hiw K
  have h2 := smash_weak_of_mono s' hsm hsw K
  have h3 : SSetW.IsWeakEquivalence (p' ▷ K).right := by
    have e : (s' ▷ K).right ≫ (p' ▷ K).right = 𝟙 _ := by
      rw [← Under.comp_right, ← comp_whiskerRight, hsp, id_whiskerRight]
      rfl
    exact SSetW.IsWeakEquivalence.of_comp_right h2 (by rw [e]; exact SSetW.isWeakEquivalence_of_isIso _)
  rw [hv, comp_whiskerRight, Under.comp_right]
  exact h1.comp h3

end StableAdams.SymmetricMonoidalLocalization.StableMonoid
