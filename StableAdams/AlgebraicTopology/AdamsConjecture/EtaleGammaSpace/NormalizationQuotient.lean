module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Normalization
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.UnnormalizedDiagram
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ZeroGrade

@[expose] public section

/-!
# The zero summand of the unnormalized Γ-diagram

For `A = preGamma P hP E` and its normalization `Ā = normFunctor A z`:

* `Zv X`: the zero summand value, `E` of the full nerve at the zero grade vector `zv X`;
* `wv`: a map `w : N ⟶ Ā(X)` of simplicial sets, read in each degree `k` as a class in
  `NLevel A X k`.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory Opposite

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P) (E : LFTSimp ⥤ SSet.{v})
  (z : ∀ k, ((preGamma P hP E).obj (FinPt.of 0)).obj k)

/-- The zero summand value. -/
noncomputable abbrev Zv (X : FinPt) : SSet.{v} := E.obj (fullL P hP (vecI (zv X)))

section lift

variable {M N : SSet.{v}} {X : FinPt} (i : M ⟶ N) [Mono i] (u : M ⟶ (preGamma P hP E).obj X)
  (w : N ⟶ PtSSet.toSSet.obj ((normFunctor (preGamma P hP E) z).obj X))
  (sq : u ≫ (quotNat (preGamma P hP E) z).app X = i ≫ w)

/-- The value of `w` as a class. -/
abbrev wv (k : SimplexCategoryᵒᵖ) (y : N.obj k) : NLevel (preGamma P hP E) X k := w.app k y

variable (hZ : (monomorphisms SSet.{v}).rlp (terminal.from (E.obj termL)))

end lift

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
