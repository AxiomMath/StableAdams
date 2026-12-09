module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.ModelStructure
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ReedyCofibrant
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.TrivialClasses
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Colimits of Reedy cofibrant diagrams of simplicial sets are homotopy invariant

For a Reedy structure `r` on a small category `D` such that constant diagrams of Kan fibrations are
Reedy fibrations (`ConstReedyFibrant r`), the colimit functor sends Reedy trivial cofibrations to
trivial cofibrations (adjunction `colim ⊣ const`), and hence, by Ken Brown's factorization in the
Reedy model structure, sends objectwise weak equivalences between Reedy cofibrant diagrams to weak
equivalences (`isWeakEquivalence_colimMap`). A diagram is Reedy cofibrant as soon as its latching
maps are monomorphisms (`isCofibrant_of_mono_latchMap`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe w u

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

open ReedyFunctorialFactorization Reedy Diagonal

attribute [local instance] KanQuillen.modelCategory reedySSetModelCategory
attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

/-- Any morphism out of an initial simplicial set is a monomorphism. -/
lemma mono_of_isInitial {X Y : SSet.{u}} (hX : IsInitial X) (f : X ⟶ Y) : Mono f := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  have h : IsInitial (X.obj n) := IsInitial.isInitialObj ((evaluation _ _).obj n) _ hX
  rw [mono_iff_injective]
  intro a
  exact ((Types.initial_iff_empty _).1 ⟨h⟩).false a |>.elim

variable {D : Type w} [SmallCategory D] {W₁ W₂ : MorphismProperty D}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
  [HasColimitsOfSize.{w, w} SSet.{u}] [HasLimitsOfSize.{w, w} SSet.{u}]

/-- The colimit functor on Reedy diagrams. -/
noncomputable abbrev colimR : ReedyDiagram r SSet.{u} ⥤ SSet.{u} := colim (J := D)

/-- Constant diagrams of Kan fibrations are Reedy fibrations. -/
def ConstReedyFibrant : Prop :=
  ∀ ⦃A B : SSet.{u}⦄ (p : A ⟶ B), fibrations SSet.{u} p →
    reedyFib r SSet.{u} ((Functor.const D).map p)

/-- **A diagram with monomorphic latching maps is Reedy cofibrant.** -/
theorem isCofibrant_of_mono_latchMap (F : ReedyDiagram r SSet.{u})
    (hF : ∀ x, Mono (latchMap r F x)) : IsCofibrant F := by
  rw [isCofibrant_iff, reedySSet_cofibration_iff.{w, u}]
  intro x
  let I : ReedyDiagram r SSet.{u} := ⊥_ _
  have h0 : ∀ y, IsInitial (I.obj y) := fun y =>
    IsInitial.isInitialObj ((evaluation _ _).obj y) _ initialIsInitial
  have hL : IsInitial (latchF r I x) :=
    isInitialColimitOfIsInitial' _ fun a => h0 a.src
  have : IsIso (latchMap r I x) := isIso_of_isInitial' hL (h0 x) _
  have e := inr_relLatch r (initial.to F) x
  have e' : relLatch r (initial.to F) x = inv (pushout.inr _ _) ≫ latchMap r F x := by
    rw [← e, IsIso.inv_hom_id_assoc]
  rw [e']
  have := hF x
  exact mono_comp _ _

variable {r}

/-- **Colimits of Reedy trivial cofibrations are trivial cofibrations.** -/
theorem trivialCofibration_colimMap (hr : ConstReedyFibrant.{w, u} r)
    {F G : ReedyDiagram r SSet.{u}} (i : F ⟶ G) [Cofibration i] [WeakEquivalence i] :
    trivialCofibrations SSet.{u} ((colimR r).map i) := by
  rw [Reedy.trivialCofibrations_eq_llp]
  intro A B p hp
  have hi : reedyCof r SSet.{u} i ∧ reedyW SSet.{u} i :=
    ⟨(HomotopicalAlgebra.cofibration_iff i).1 inferInstance,
      (HomotopicalAlgebra.weakEquivalence_iff i).1 inferInstance⟩
  have key : HasLiftingProperty (C := D ⥤ SSet.{u}) i ((Functor.const D).map p) :=
    hasLiftingProperty_reedyTrivCof_reedyFib r i _ hi (hr p hp)
  exact (colimConstAdj.hasLiftingProperty_iff i p).2 key

/-- **Homotopy invariance of Reedy colimits.** An objectwise weak equivalence between Reedy
cofibrant diagrams induces a weak equivalence of colimits. -/
theorem isWeakEquivalence_colimMap (hr : ConstReedyFibrant.{w, u} r)
    {F G : ReedyDiagram r SSet.{u}} [IsCofibrant F] [IsCofibrant G] (f : F ⟶ G)
    (hf : ∀ x, SSetW.IsWeakEquivalence (f.app x)) :
    SSetW.IsWeakEquivalence ((colimR r).map f) := by
  have : WeakEquivalence f := (reedySSet_weakEquivalence_iff.{w, u} f).2 hf
  let h : CofibrantBrownFactorization f := Nonempty.some inferInstance
  have : Cofibration h.i := (HomotopicalAlgebra.cofibration_iff _).2 h.hi
  have hi : SSetW.IsWeakEquivalence ((colimR r).map h.i) :=
    (trivialCofibration_colimMap hr h.i).2
  have hs : SSetW.IsWeakEquivalence ((colimR r).map h.s) :=
    (trivialCofibration_colimMap hr h.s).2
  have hp : SSetW.IsWeakEquivalence ((colimR r).map h.p) := by
    refine SSetW.IsWeakEquivalence.of_comp_right hs ?_
    have : (colimR r).map h.s ≫ (colimR r).map h.p = 𝟙 _ := by
      rw [← Functor.map_comp, h.s_p, CategoryTheory.Functor.map_id]
    rw [this]
    exact SSetW.isWeakEquivalence_id _
  have e : (colimR r).map f = (colimR r).map h.i ≫ (colimR r).map h.p := by
    rw [← Functor.map_comp, h.fac]
  rw [e]
  exact hi.comp hp

end StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
