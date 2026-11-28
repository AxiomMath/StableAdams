module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomology
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivial homotopy groups of the levels of `HM`

* `subsingleton_pi_level_of_ne`: `π_j(|∇(HM)(n)|, ∗) = 0` for `j ≥ 1`, `j ≠ n` (the Moore computation);
* `subsingleton_pi_zero_level`: `π₀(|∇(HM)(n+1)|)` is a point (a single vertex);
* `bijective_of_subsingleton`: a map from an inhabited type with at most one element to a type with
  at most one element is bijective.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel

variable (M : Type) [AddCommGroup M]

/-- **`π_j(|∇(HM)(n)|, ∗) = 0` for `j ≥ 1`, `j ≠ n`.** -/
theorem subsingleton_pi_level_of_ne (n j : ℕ) (h : j ≠ n) (hj : 1 ≤ j) :
    Subsingleton (HomotopyGroup (Fin j) (realLevel M n) (PtSSet.realBase ((gammaSpace M).nablaLevel n))) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hz : Subsingleton ((moore (levelModule M n)).homology (k + 1)) :=
    ModuleCat.subsingleton_of_isZero (isZero_moore_homology_level M n (k + 1) h)
  have : Subsingleton (KanCx.π (U (levelModule M n)) (k + 1) (zeroV (levelModule M n))) :=
    (homotopyEquiv (levelModule M n) k).injective.subsingleton
  exact (levelPiEquiv M n (k + 1)).symm.injective.subsingleton

theorem subsingleton_kanPi_zero (K : SSet.{0}) [SSet.KanComplex K] (x : K _⦋0⦌) [Subsingleton (K _⦋0⦌)] :
    Subsingleton (KanCx.π K 0 x) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  congr 1
  ext : 1
  exact SSet.yonedaEquiv.injective (Subsingleton.elim _ _)

/-- **`π₀(|∇(HM)(n+1)|)` is a point.** -/
theorem subsingleton_pi_zero_level (n : ℕ) :
    Subsingleton (HomotopyGroup (Fin 0) (realLevel M (n + 1))
      (PtSSet.realBase ((gammaSpace M).nablaLevel (n + 1)))) := by
  have : Subsingleton (KanCx.π (U (levelModule M (n + 1))) 0 (zeroV (levelModule M (n + 1)))) :=
    @subsingleton_kanPi_zero _ _ _ (StableAdams.ConnectiveComplexKTheory.GammaConnectivity.nablaLevel_zero_subsingleton (gammaSpace M) n)
  exact (levelPiEquiv M (n + 1) 0).symm.injective.subsingleton

theorem bijective_of_subsingleton {α β : Type*} [Inhabited α] [Subsingleton α] [Subsingleton β] (f : α → β) :
    Function.Bijective f :=
  ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩

end StableAdams.ConnectiveComplexKTheory.HZ
