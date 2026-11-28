module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Defs
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Basic
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.WeakEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transfer of homology equivalences along squares of weak equivalences

`transfer_weak`: in a commutative square of spaces whose horizontal maps are weak homotopy
equivalences, one vertical map is a homology equivalence with coefficients in a field `k` iff the
other is.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest

 StableAdams.ArithmeticFractureSquare.CubeAttachment StableAdams.ArithmeticFractureSquare.BorelGroups StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.TorusBorel

/-! ### Transfer along squares of weak equivalences -/

section Transfer

variable (k : Type u) [Field k] {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']

/-- In a commutative square whose horizontal maps are weak homotopy equivalences, one vertical
map is a `k`-homology equivalence iff the other is. -/
theorem transfer_weak (i : C(X', X)) (i' : C(Y', Y)) (g : C(X, Y)) (g' : C(X', Y'))
    (w : g.comp i = i'.comp g') (hi : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence i)
    (hi' : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence i') :
    IsHomologyEquiv (ModuleCat.of k k) (TopCat.ofHom g) ↔
      IsHomologyEquiv (ModuleCat.of k k) (TopCat.ofHom g') :=
  isHomologyEquiv_iff_of_square _ (i := TopCat.ofHom i) (i' := TopCat.ofHom i')
    (by ext x; exact DFunLike.congr_fun w x)
    (StableAdams.ArithmeticFractureSquare.DiscreteOrbit.isHomologyEquiv_of_isWeak k (TopCat.ofHom i) hi)
    (StableAdams.ArithmeticFractureSquare.DiscreteOrbit.isHomologyEquiv_of_isWeak k (TopCat.ofHom i') hi')

end Transfer

end StableAdams.ArithmeticFractureSquare.TorusBorel
