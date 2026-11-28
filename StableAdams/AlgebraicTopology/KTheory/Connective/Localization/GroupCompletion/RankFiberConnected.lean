module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.FiberwiseSegal
public import StableAdams.AlgebraicTopology.KTheory.Connective.RankPi0
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Rank
import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.PiZero
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Components
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank fibres of the virtual model `sGamma = S⁻¹𝒰` are connected

Part of the target-side input of the recognition criterion for `φ = kLocVToS (pUFunctor p)` (vertex and `π₀` of
the actual `sGamma` rank fibres):

* **`bijective_mapπ₀_sRank_one`**: `sRank : sGamma(𝟏) → ℤ` is bijective on components (`sPi0Rank_bijective`,
  `MonoidGamma.evalOne_bijective`);
* **`isPiZeroBij_sRank`**: `sRank` is bijective on components at every level (`sGamma_isSpecial`,
  `GammaSpace.piZeroSegal_bijective`; pattern of `isPiZeroBij_rankHom`);
* **`isConnected_fib_sRank`**: every rank fibre of every `sGamma(X)`, including every rank-zero (virtual) fibre, is
  connected; **`vertex_fib_sRank`**: it has a vertex;
* **`segFib_sGamma_weak`**: the fibrewise Segal maps of `sGamma` are weak equivalences (`isSpecial_iff_segFib`).
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-- **`sRank` is bijective on the components of `sGamma(𝟏)`.** -/
theorem bijective_mapπ₀_sRank_one :
    Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of 1)))) := by
  have h : sPi0Rank = evalOne ℤ ∘ SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of 1))) := rfl
  have hb := sPi0Rank_bijective
  rw [h] at hb
  exact (Function.Bijective.of_comp_iff' (evalOne_bijective (M := ℤ)) _).1 hb

theorem piZeroSegal_sRank (n : ℕ) (a : (sGamma.level n).π₀) :
    (gammaSpace ℤ).piZeroSegal n (SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of n))) a) =
      fun i => SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of 1))) (sGamma.piZeroSegal n a i) := by
  funext i
  induction a using SSet.π₀.rec with | mk x => ?_
  have hn := congrArg (fun f => (f.app (op ⦋0⦌)).toFun x) (sRank.hom.naturality (FinPt.proj n i))
  exact congrArg SSet.π₀.mk hn.symm

/-- **`sRank` is bijective on components at every level.** -/
theorem isPiZeroBij_sRank : IsPiZeroBij sRank := by
  intro X
  change Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of X.n))))
  have hS := GammaSpace.piZeroSegal_bijective sGamma_isSpecial X.n
  have hS' := GammaSpace.piZeroSegal_bijective (MonoidGamma.isSpecial ℤ) X.n
  refine (Function.Bijective.of_comp_iff' hS' _).1 ?_
  have : (gammaSpace ℤ).piZeroSegal X.n ∘ SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of X.n))) =
      (fun g i => SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of 1))) (g i)) ∘
        sGamma.piZeroSegal X.n := funext (piZeroSegal_sRank X.n)
  rw [this]
  refine Function.Bijective.comp ?_ hS
  exact (Equiv.piCongrRight fun _ => Equiv.ofBijective _ bijective_mapπ₀_sRank_one).bijective

/-- **Every rank fibre of `sGamma(X)`, including the rank-zero virtual fibre, is connected.** -/
theorem isConnected_fib_sRank (X : FinPt) (v : Vec ℤ X) : (fib sRank X v).IsConnected :=
  (bijective_iff_fib_connected sRank X).1 (isPiZeroBij_sRank X) v

/-- **Every rank fibre of `sGamma(X)` has a vertex.** -/
theorem vertex_fib_sRank (X : FinPt) (v : Vec ℤ X) : Nonempty ((fib sRank X v) _⦋0⦌) := by
  have := isConnected_fib_sRank X v
  exact (SSet.isConnected_iff _).1 this |>.2

/-- **The fibrewise Segal maps of `sGamma` are weak equivalences.** -/
theorem segFib_sGamma_weak (n : ℕ) (v : Vec ℤ (FinPt.of n)) : SSetW.IsWeakEquivalence (segFib sRank n v) :=
  (isSpecial_iff_segFib sRank).1 sGamma_isSpecial n v

end StableAdams.AlgebraicPermutativeCategories.RankLocal
