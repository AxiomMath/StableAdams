module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusion
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.FundamentalGroupoidCriterion
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomologyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular-bar weak equivalences from level homotopy equivalences

The selected singular nerve `B_sing C = diag Sing N_• C` is literally the diagonal
`StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag` of the bisimplicial set `p ↦ Sing (N_p C)`, and the map induced by a
continuous internal functor is the diagonal of the levelwise singular maps (`singNerveMap_eq_gammaDiag`).

If each level map `N_p Φ` is the forward map of a homotopy equivalence of spaces, then
`Sing (N_p Φ)` is a Kan–Quillen weak equivalence (`SSetW.IsWeakEquivalence`): a homotopy equivalence
is a weak homotopy equivalence (`IsWeakHomotopyEquivalence.of_homotopyEquiv`), Riou's `W` of the
baseline singular map is that classical condition
(`ProperModelDerivedPullback.riouW_baselineSingular_iff_isWeakHomotopyEquivalence`), and on Kan complexes Riou's `W` is the
selected weak equivalence (`SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence`).  The diagonal invariance
`Diagonal.diag_weakEquivalence_of_levelwise` then gives a weak equivalence of singular nerves.

The homotopy inverses are used only for the level hypotheses; they are not assumed to be maps of
bisimplicial sets.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification Opposite ContinuousMap
open scoped Simplicial

universe u

namespace StableAdams.ConnectiveComplexKTheory

/-- A homotopy equivalence of spaces induces a selected weak equivalence of singular complexes. -/
theorem isWeakEquivalence_toSSet_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f.hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (TopCat.toSSet.map f) :=
  (StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1
    ((StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.riouW_baselineSingular_iff_isWeakHomotopyEquivalence f).2 hf)

/-- **The selected singular nerve is the diagonal** of the singular bisimplicial set. -/
theorem singNerveMap_eq_gammaDiag {A B : ContArrowCat.{u}} (Φ : ContArrowFunctor A B) :
    Φ.singNerveMap = StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (Functor.whiskerRight Φ.nerveMap TopCat.toSSet) :=
  rfl

/-- **Weak invariance of singular nerves**: level homotopy equivalences give a selected weak
equivalence of singular nerves. -/
theorem isWeakEquivalence_singNerveMap_of_level {A B : ContArrowCat.{u}} (Φ : ContArrowFunctor A B)
    (e : ∀ p : ℕ, HomotopyEquiv (A.internalNerve.obj (op ⦋p⦌)) (B.internalNerve.obj (op ⦋p⦌)))
    (he : ∀ p, ⇑(e p).toFun = ⇑(Φ.nerveMap.app (op ⦋p⦌))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence Φ.singNerveMap := by
  rw [singNerveMap_eq_gammaDiag Φ]
  refine StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise _ fun m => ?_
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ p =>
  refine isWeakEquivalence_toSSet_map _ ?_
  have h := StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (e p)
  have hfun : (e p).toFun = (Φ.nerveMap.app (op ⦋p⦌)).hom := ContinuousMap.ext fun x => congrFun (he p) x
  rw [hfun] at h
  exact h

variable {H G : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

/-- **Singular-bar group invariance** (group-only bar): a continuous homomorphism whose underlying
map is the forward map of a homotopy equivalence induces a Kan–Quillen weak equivalence of selected
singular bars.  No homotopy inverse is required to be a homomorphism. -/
theorem isWeakEquivalence_singBarMap_of_homotopyEquiv (f : H →* G) (hf : Continuous f) (e : H ≃ₕ G)
    (he : ∀ x, e x = f x)
    [∀ p, UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → H))]
    [∀ p, UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → G))] :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singBarMap f hf) :=
  isWeakEquivalence_singNerveMap_of_level (barFunctor f hf)
    (fun p => barLevelHomotopyEquiv e p) (fun p => barLevelHomotopyEquiv_apply f hf e he p)

open StableAdams.PolarDeformationRetraction

/-- **`B_sing U(n) → B_sing GL_n` is a Kan–Quillen weak equivalence**, for every `n ≥ 0`, induced by
the inclusion homomorphism. -/
theorem isWeakEquivalence_unitaryBarComparison (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (unitaryBarComparison n) := by
  obtain ⟨e, he⟩ := unitary_inclusion_homotopyEquiv n
  exact isWeakEquivalence_singBarMap_of_homotopyEquiv _ _ e he

end StableAdams.ConnectiveComplexKTheory
