module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.Topology.Homotopy.HomotopyPullback.MappingPathZigzag
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The arithmetic inputs of `κ₂` on the realized rigid May models

At a positive grade `I` (`I ≠ 0`), the universe-one topological `GL(𝒟)` section
`G_S = collapse (U (Sing |rigN_{GL(𝒟)}(J, S)^{an}|))` receives a weak equivalence
`glMayToGU : U (diag Sing N(|O_J|_{up S} ⋊ GL_J(ℂ))) ⟶ G_S` (`weq_glMayToGU`): the ulift of `glMayToTop`
followed by the collapse isomorphism. Hence

* simple connectivity of the realized May model gives that of `|G_S|` (`sc_topGL`);
* finite generation of the integral homology `H_k(-; ULift ℤ)` transfers (`fin_topGL`), by the
  invariance of `singH` under weak homotopy equivalences.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.Serre
 StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable {n : ℕ} {I : Vec n} (S : RS n)

/-- The universe-one realized rigid May model of `(𝒟, GL)` at `(J, S)`. -/
abbrev glMayU : SSet.{1} := SSet.uliftFunctor.{1, 0}.obj (diag.obj (StableAdams.SimplicialSpaceRealization.singBis (glNerve n I S)))

/-- **The realized May model into the universe-one topological `GL(𝒟)` section**, at a positive grade. -/
def glMayToGU (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    glMayU (I := I) S ⟶ (GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj S :=
  SSet.uliftFunctor.{1, 0}.map (glMayToTop n I S) ≫ (collapseIsoOfNot hc _).inv

theorem weq_glMayToGU (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) : SSetW.IsWeakEquivalence (glMayToGU S hc) :=
  (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (weq_glMayToTop n I S)).comp
    (SSetW.isWeakEquivalence_of_isIso (f := (collapseIsoOfNot hc _).inv))

/-- **Simple connectivity transfers from the realized May model.** -/
theorem sc_topGL (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) [SimplyConnectedSpace (SSet.toTop.obj (glMayU (I := I) S))] :
    SimplyConnectedSpace (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj S)) :=
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.simplyConnectedSpace_of_weq (SSet.toTop.map (glMayToGU S hc)).hom
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence (weq_glMayToGU S hc))

/-- **Finite integral homology transfers from the realized May model.** -/
theorem fin_topGL (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))
    (hN : ∀ k : ℕ, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj (glMayU (I := I) S))) k)) (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj S))) k) :=
  Module.Finite.iff_addGroup_fg.2 ((StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{1} ℤ)
    (SSet.toTop.map (glMayToGU S hc)) (weq_glMayToGU S hc) k).1 (Module.Finite.iff_addGroup_fg.1 (hN k)))

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.ModP.Et
