module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bott spectra with level-dependent Bott maps

For a family `β j : ℂP¹ × T → T` of maps constant on the wedge, `omSpecV β` is the spectrum with the
levels `omE` (`Sing T`, `Sing ΩT`) and the structure maps `omSigmaV β`: `sigEven (β j)` from level
`2j` and the evaluation `sigOdd` from level `2j + 1`.
-/

noncomputable section

open CategoryTheory Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- The structure maps with level-dependent Bott maps. -/
def omSigmaV : ∀ (β : ℕ → C(Grass 1 2 × Tel, Tel)) (_ : ∀ j x, β j (P0, x) = tb) (_ : ∀ j y, β j (y, tb) = tb)
    (n : ℕ), PtSSet.smash ptCircle.{0} (omE n) ⟶ omE (n + 1)
  | β, hP, hT, 0 => sigEven (β 0) (hP 0) (hT 0)
  | _, _, _, 1 => sigOdd
  | β, hP, hT, n + 2 => omSigmaV (fun j => β (j + 1)) (fun j => hP (j + 1)) (fun j => hT (j + 1)) n

/-- **The Bott spectrum with level-dependent Bott maps.** -/
def omSpecV (β : ℕ → C(Grass 1 2 × Tel, Tel)) (hP : ∀ j x, β j (P0, x) = tb) (hT : ∀ j y, β j (y, tb) = tb) :
    Spectrum.{0} :=
  ⟨omE, omSigmaV β hP hT⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
