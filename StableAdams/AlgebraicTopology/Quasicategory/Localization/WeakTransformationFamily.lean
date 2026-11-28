module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JHomotopyOfEdge
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverse
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Precomposition on vertices of function complexes

`pre_toV`: for `f : K' ⟶ K` and `q : K ⟶ D`, precomposition with `f` sends the vertex of
`Fun(K, D)` of `q` to the vertex of `Fun(K', D)` of `f ≫ q`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core

universe w in
lemma pre_toV {K K' D : SSet.{w}} (f : K' ⟶ K) (q : K ⟶ D) :
    (JInv.pre D f).app _ (CTest.toV q) = CTest.toV (f ≫ q) := by
  change (f ▷ Δ[0]) ≫ fst K Δ[0] ≫ q = fst K' Δ[0] ≫ f ≫ q
  rw [whiskerRight_fst_assoc]

end StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
