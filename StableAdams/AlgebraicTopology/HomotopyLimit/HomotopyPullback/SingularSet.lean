module

public import StableAdams.Topology.Homotopy.SerreFibration.ChangeOfBaseComparison
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.HomotopyFiberCriterion
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianInvariance
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy cartesian squares of singular complexes from actual fibres

For a strict square of topological spaces `q ∘ a = f ∘ p` (`p : X → B`, `q : X' → B'`):

* `ordDerivedFibreMap_const_over`: the ordinary derived-fibre map restricted to actual fibres (constant paths) is the
  actual fibre map `fiberMapOver a f w b : p⁻¹ b → q⁻¹ (f b)`;
* **`isOrdHomotopyCartesian_of_fibre`**: if `p`, `q` are Serre fibrations and every actual fibre map (over **every**
  point `b` of the source base) is a weak homotopy equivalence, the square is homotopy cartesian
  (`RestrictedEndRoofComparison.IsOrdHomotopyCartesian`);
* **`isHomotopyCartesian_toSSet_iff`**: the singular square `Sing X → Sing X'` over `Sing B → Sing B'` is homotopy
  cartesian (`ProperModelDerivedPullback.sSetFact`) iff the topological square is (realization detects homotopy cartesian squares, and the
  four counits `|Sing T| → T` are weak);
* **`isHomotopyCartesian_toSSet_of_fibre`**: hence the singular square of Serre fibrations with weak actual fibre maps
  is homotopy cartesian.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels

universe u

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Ord

variable {X B X' B' : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace X'] [TopologicalSpace B']
  (p : C(X, B)) (q : C(X', B')) (a : C(X, X')) (f : C(B, B')) (w : q.comp a = f.comp p)

/-- The derived-fibre map restricted along the constant-path inclusions is the actual fibre map. -/
theorem ordDerivedFibreMap_const_over (b : B) :
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap p q a f w b).comp (fiberMap (mappingPathConst p) rfl b) =
      (fiberMap (mappingPathConst q) rfl (f b)).comp (fiberMapOver a f w b) := by
  ext z
  · rfl
  · exact (congrArg (fun φ : C(X, B') => φ z.1) w).symm

/-- **Serre fibrations with weak actual fibre maps over every point form a homotopy cartesian square.** -/
theorem isOrdHomotopyCartesian_of_fibre (hp : IsSerreFibration p) (hq : IsSerreFibration q)
    (hw : ∀ b, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (fiberMapOver a f w b)) :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian p q a f w := by
  refine (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isOrdHomotopyCartesian_iff p q a f w).2 fun b => ?_
  have h2 : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap p q a f w b).comp (fiberMap (mappingPathConst p) rfl b)) := by
    rw [ordDerivedFibreMap_const_over]
    exact (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_fibre_to_hofib hq (f b)).comp (hw b)
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_right
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_fibre_to_hofib hp b) h2

end Ord

section Sing

variable {X B X' B' : TopCat.{u}} (p : X ⟶ B) (q : X' ⟶ B') (α : X ⟶ X') (f : B ⟶ B') (w : p ≫ f = α ≫ q)

include w in
theorem toSSet_square : TopCat.toSSet.map p ≫ TopCat.toSSet.map f = TopCat.toSSet.map α ≫ TopCat.toSSet.map q := by
  rw [← Functor.map_comp, ← Functor.map_comp, w]

include w in
theorem hom_square : q.hom.comp α.hom = f.hom.comp p.hom := by
  rw [← TopCat.hom_comp, ← TopCat.hom_comp, w]

theorem counit_nat {T T' : TopCat.{u}} (h : T ⟶ T') (z : SSet.toTop.obj (TopCat.toSSet.obj T)) :
    (sSetTopAdj.counit.app T').hom ((SSet.toTop.map (TopCat.toSSet.map h)).hom z) =
      h.hom ((sSetTopAdj.counit.app T).hom z) :=
  ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality h) z

/-- **A singular square is homotopy cartesian iff the topological square is.** -/
theorem isHomotopyCartesian_toSSet_iff :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact (TopCat.toSSet.map f) (TopCat.toSSet.map q)
        (TopCat.toSSet.map p) (TopCat.toSSet.map α) (toSSet_square p q α f w) ↔
      StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian p.hom q.hom α.hom f.hom (hom_square p q α f w) := by
  refine (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized _ _ _ _ (toSSet_square p q α f w)).trans ?_
  refine StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.isOrdHomotopyCartesian_iff_of_weq _ _
    (sSetTopAdj.counit.app X).hom (sSetTopAdj.counit.app X').hom (sSetTopAdj.counit.app B).hom
    (sSetTopAdj.counit.app B').hom ?_ ?_ ?_ ?_ (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit X)
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit X')
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit B)
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit B')
  · exact ContinuousMap.ext fun z => (counit_nat p z).symm
  · exact ContinuousMap.ext fun z => (counit_nat q z).symm
  · exact ContinuousMap.ext fun z => (counit_nat α z).symm
  · exact ContinuousMap.ext fun z => (counit_nat f z).symm

/-- **The singular square of Serre fibrations with weak actual fibre maps is homotopy cartesian.** -/
theorem isHomotopyCartesian_toSSet_of_fibre (hp : IsSerreFibration p.hom) (hq : IsSerreFibration q.hom)
    (hw : ∀ b, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (fiberMapOver α.hom f.hom (hom_square p q α f w) b)) :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact (TopCat.toSSet.map f) (TopCat.toSSet.map q)
      (TopCat.toSSet.map p) (TopCat.toSSet.map α) (toSSet_square p q α f w) :=
  (isHomotopyCartesian_toSSet_iff p q α f w).2 (isOrdHomotopyCartesian_of_fibre _ _ _ _ _ hp hq hw)

end Sing

end StableAdams.SectionedFibrationClassification.CBar
