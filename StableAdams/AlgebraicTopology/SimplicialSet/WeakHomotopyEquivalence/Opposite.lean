module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reversal preserves weak equivalences

The covariant involution `opFunctor : SSet ⥤ SSet` preserves Kan–Quillen weak equivalences:
factor `f = p ∘ i` with `i` a trivial cofibration (lifting against all Kan fibrations) and `p` a
Kan fibration; then `p` is a trivial fibration (lifting against all monomorphisms). Reversal
preserves both lifting classes, and both are weak equivalences.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial

namespace StableAdams.SectionedFibrationClassification

namespace SliceIface

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-- Lifting with a reversed left map is lifting against the reversed right map. -/
lemma hasLiftingProperty_op_left_iff {A B X Y : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty (opFunctor.map i) p ↔ HasLiftingProperty i (opFunctor.map p) := by
  refine Iff.trans ?_ (hasLiftingProperty_op_iff i (opFunctor.map p))
  exact (HasLiftingProperty.iff_of_arrow_iso_right (opFunctor.map i)
    (Arrow.isoMk (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app Y)
      (opFunctorCompOpFunctorIso.hom.naturality p).symm)).symm

lemma hasLiftingProperty_op_right_iff {A B X Y : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty i (opFunctor.map p) ↔ HasLiftingProperty (opFunctor.map i) p :=
  (hasLiftingProperty_op_left_iff i p).symm

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **Reversal preserves weak equivalences of simplicial sets.** -/
theorem isWeakEquivalence_op {A B : SSet.{u}} {f : A ⟶ B} (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (opFunctor.map f) := by
  let F := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) f
  have hiW : SSetW.IsWeakEquivalence F.i := F.hi.2
  have : Cofibration F.i := (cofibration_iff _).2 F.hi.1
  have : WeakEquivalence F.i := (weakEquivalence_iff _).2 hiW
  have : Fibration F.p := (HomotopicalAlgebra.fibration_iff _).2 F.hp
  have hpW : SSetW.IsWeakEquivalence F.p := by
    have : WeakEquivalence (F.i ≫ F.p) := by rw [F.fac]; exact (weakEquivalence_iff _).2 hf
    exact (weakEquivalence_iff _).1 (weakEquivalence_of_precomp F.i F.p)
  -- `op i` lifts against every Kan fibration, hence is anodyne, hence weak
  have hiop : SSetW.IsWeakEquivalence (opFunctor.map F.i) := by
    refine anodyneExtensions_le_weakEquivalences _ ?_
    intro X Y q hq
    have : Fibration q := (HomotopicalAlgebra.fibration_iff _).2 hq
    have : Fibration (opFunctor.map q) := (fibration_op_iff q).2 inferInstance
    exact (hasLiftingProperty_op_left_iff F.i q).2 (ModelCategory.cm4a _ _)
  -- `op p` lifts against every monomorphism
  have hpop : SSetW.IsWeakEquivalence (opFunctor.map F.p) := by
    have hm := KQ.rlp_mono_of_trivialFibration F.p
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance |> fun h => by
        rwa [SSet.modelCategoryQuillen.fibrations_eq] at h) hpW
    refine (KQ.trivialFibration_of_rlp_mono _ ?_).2
    intro X Y j hj
    have : Mono j := hj
    have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
    have : Mono (opFunctor.map j) := inferInstance
    exact (hasLiftingProperty_op_right_iff j F.p).2 (hm _ (monomorphisms.infer_property _))
  have h := hiop.comp hpop
  rwa [← Functor.map_comp, F.fac] at h

end SliceIface

end StableAdams.SectionedFibrationClassification
