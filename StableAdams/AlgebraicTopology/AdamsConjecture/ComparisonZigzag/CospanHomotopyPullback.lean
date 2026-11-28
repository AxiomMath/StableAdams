module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.CanonicalArithmeticCospan
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The points arrow on rigid sections

* `simplyConnected_of_weakHE`: simple connectivity passes backward along a weak homotopy
  equivalence;
* `fPts`: the map `τ̃` of the uncompleted points Γ-spaces on the rigid sections at `(𝐧, I)`, as an
  arrow from the sections of `ptUEN` into `GU (Wgl n I)`.
-/

open CategoryTheory Limits Opposite Simplicial
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.SphereDegree
  StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.ModP
open scoped Topology

noncomputable section

universe w v' u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- Simple connectivity passes backward along a weak homotopy equivalence. -/
theorem simplyConnected_of_weakHE {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {g : C(A, B)}
    (hg : IsWeakHomotopyEquivalence g) [SimplyConnectedSpace B] : SimplyConnectedSpace A := by
  obtain ⟨h1, h2⟩ := conn_of_weakHE hg
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 h2

/-! ### The points `τ̃` -/

section Paper

open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.GradedPermCat AlgebraicGeometry
  StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison MonoidalCategory

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- The points `τ̃` on rigid sections, as an arrow into `GU`. -/
abbrev fPts (eU₁ eU₃ : Vtx (ptsF (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) :
    (ptUEN eU₁).X.sec n I ⟶ GU (Wgl n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :=
  secNat (rigTau (ptsF (𝟭 SSet.{0})) eU₁ eU₃) n I

end Paper

end StableAdams.ArithmeticFractureSquare.ModP.Et
