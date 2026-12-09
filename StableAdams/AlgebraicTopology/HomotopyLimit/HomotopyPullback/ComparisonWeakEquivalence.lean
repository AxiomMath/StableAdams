module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory
noncomputable section
namespace StableAdams.IntervalObjectMappingCone
universe u

theorem weak_of_homotopyPullback_comparison
    {A B C X A' B' C' X' : SSet.{u}}
    {a : A ⟶ C} {b : B ⟶ C} {f : X ⟶ A} {g : X ⟶ B}
    {a' : A' ⟶ C'} {b' : B' ⟶ C'} {f' : X' ⟶ A'} {g' : X' ⟶ B'}
    (w : f ≫ a = g ≫ b) (w' : f' ≫ a' = g' ≫ b')
    (h : IsHomotopyCartesian sSetFact a b f g w)
    (h' : IsHomotopyCartesian sSetFact a' b' f' g' w')
    (αA : A ⟶ A') (αB : B ⟶ B') (αC : C ⟶ C') (αX : X ⟶ X')
    (wa : a ≫ αC = αA ≫ a') (wb : b ≫ αC = αB ≫ b')
    (wf : f ≫ αA = αX ≫ f') (wg : g ≫ αB = αX ≫ g')
    (hA : SSetW.IsWeakEquivalence αA) (hB : SSetW.IsWeakEquivalence αB)
    (hC : SSetW.IsWeakEquivalence αC) : SSetW.IsWeakEquivalence αX := by
  have : WeakEquivalence αA := (KanQuillen.weakEquivalence_iff _).2 hA
  have : WeakEquivalence αB := (KanQuillen.weakEquivalence_iff _).2 hB
  have : WeakEquivalence αC := (KanQuillen.weakEquivalence_iff _).2 hC
  have : WeakEquivalence (comparison sSetFact a b f g w) := (weakEquivalence_iff _).2 h
  have : WeakEquivalence (comparison sSetFact a' b' f' g' w') := (weakEquivalence_iff _).2 h'
  have := weakEquivalence_hPullbackMap sSetFact a b a' b' αA αB αC wa wb
  have e := comparison_hPullbackMap sSetFact a b f g w a' b' f' g' w'
    αA αB αC αX wa wb wf wg
  have : WeakEquivalence (αX ≫ comparison sSetFact a' b' f' g' w') := by
    rw [← e]
    infer_instance
  exact (KanQuillen.weakEquivalence_iff _).1
    (weakEquivalence_of_postcomp αX (comparison sSetFact a' b' f' g' w'))

theorem weak_of_strictPullback_comparison
    {A B C X A' B' C' X' : SSet.{u}}
    {a : A ⟶ C} {b : B ⟶ C} {f : X ⟶ A} {g : X ⟶ B}
    {a' : A' ⟶ C'} {b' : B' ⟶ C'} {f' : X' ⟶ A'} {g' : X' ⟶ B'}
    (sq : IsPullback f g a b) (sq' : IsPullback f' g' a' b')
    (hb : SSet.modelCategoryQuillen.J.rlp b) (hb' : SSet.modelCategoryQuillen.J.rlp b')
    (αA : A ⟶ A') (αB : B ⟶ B') (αC : C ⟶ C') (αX : X ⟶ X')
    (wa : a ≫ αC = αA ≫ a') (wb : b ≫ αC = αB ≫ b')
    (wf : f ≫ αA = αX ≫ f') (wg : g ≫ αB = αX ≫ g')
    (hA : SSetW.IsWeakEquivalence αA) (hB : SSetW.IsWeakEquivalence αB)
    (hC : SSetW.IsWeakEquivalence αC) : SSetW.IsWeakEquivalence αX :=
  weak_of_homotopyPullback_comparison sq.w sq'.w
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_of_isPullback sq hb)
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_of_isPullback sq' hb')
    αA αB αC αX wa wb wf wg hA hB hC

end StableAdams.IntervalObjectMappingCone
