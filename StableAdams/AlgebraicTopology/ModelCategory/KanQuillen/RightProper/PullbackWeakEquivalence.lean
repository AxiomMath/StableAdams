module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullbackClosure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Right properness of the Kan–Quillen model structure

Pulling a weak equivalence back along a Kan fibration gives a weak equivalence. Factor `f = j ≫ q` with `j`
anodyne and `q` a Kan fibration; `q` is a weak equivalence by two-out-of-three, hence a trivial fibration
(`keyFacts`). The pullback of `f` is the pullback of `j` along a Kan fibration (anodyne, `anodyne_le_PBA`)
followed by a pullback of `q` (a trivial fibration, stable under base change).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen RightProper

/-- **Simplicial right properness.** -/
theorem simplicial_right_properness {X Y E P : SSet.{u}} (f : X ⟶ Y) (p : E ⟶ Y)
    [HomotopicalAlgebra.Fibration p] (fst : P ⟶ E) (snd : P ⟶ X) (h : IsPullback fst snd p f)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence fst := by
  let F := (functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).factorizationData f
  have hqw : SSetW.IsWeakEquivalence F.p :=
    SSetW.IsWeakEquivalence.of_comp_right (anodyneExtensions_le_weakEquivalences _ F.hi) (by rw [F.fac]; exact hf)
  have hqI : I.rlp F.p := keyFacts.trivialFibration_of_fibration _ (by rw [← fibrations_eq]; exact F.hp) hqw
  let a : P ⟶ pullback p F.p := pullback.lift fst (snd ≫ F.i) (by rw [h.w, Category.assoc, F.fac])
  have ha1 : a ≫ pullback.fst p F.p = fst := pullback.lift_fst _ _ _
  have ha2 : a ≫ pullback.snd p F.p = snd ≫ F.i := pullback.lift_snd _ _ _
  have outer : IsPullback (a ≫ pullback.fst p F.p) snd p (F.i ≫ F.p) := by
    rw [ha1, F.fac]
    exact h
  have sq : IsPullback a snd (pullback.snd p F.p) F.i :=
    IsPullback.of_right outer ha2 (IsPullback.of_hasPullback p F.p)
  have haw : SSetW.IsWeakEquivalence a :=
    anodyneExtensions_le_weakEquivalences _ (anodyne_le_PBA _ F.hi _ a snd sq)
  have hbI : I.rlp (pullback.fst p F.p) := I.rlp.of_isPullback (IsPullback.of_hasPullback p F.p).flip hqI
  rw [← ha1]
  exact SSetW.IsWeakEquivalence.comp haw (rlp_I_le_weakEquivalences _ hbI)

end StableAdams.SectionedFibrationClassification
