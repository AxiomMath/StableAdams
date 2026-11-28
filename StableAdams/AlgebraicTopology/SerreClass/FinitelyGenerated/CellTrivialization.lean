module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Coefficients
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite integral homology of the total space of a cell-trivialized map

`fgm_total_of_cellTriv`: for `f : X ⟶ Y` with a cell trivialization `T : CellTriv f F`, if every
`H_p(Y; ℤ)` and every `H_q(F; ℤ)` is finitely generated, so is every `H_n(X; ℤ)`: the `E²`-page
`H_p(Y; H_q(F))` is finitely generated (finitely generated coefficients, `fg_coeffH`), and the
abutment lies in the Serre class of finitely generated groups.
-/

noncomputable section

open CategoryTheory Limits Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

instance fact_fg_int : Fact (AddGroup.FG ℤ) := ⟨(fg_iff_moduleFinite).2 inferInstance⟩

/-- `H_p(Y; M)` is finitely generated for finitely generated `M` when `H(Y; ℤ)` is. -/
theorem fgm_homology_coeff (Y : SSet.{0}) (hY : ∀ p, FGM (Y.homology intCoeff p)) (M : ModuleCat.{0} ℤ)
    (hM : FGM M) (p : ℕ) : FGM (Y.homology M p) :=
  fg_coeffH Y p (fun j _ => hY j) M hM

/-- **Total finite generation for a cell-trivialized map.** -/
theorem fgm_total_of_cellTriv {X Y F : SSet.{0}} {f : X ⟶ Y} (T : CellTriv f F)
    (hY : ∀ p, FGM (Y.homology intCoeff p)) (hF : ∀ q, FGM (F.homology intCoeff q)) (n : ℕ) :
    FGM (X.homology intCoeff n) :=
  serre_abutment intCoeff (fil f) (fil_mono f) (fil_zero f) (fil_hfil f) isSerreClass_fgm n fun p _ =>
    fgm_of_iso (T.e2IsoHomology intCoeff (n - p) p).symm
      (fgm_homology_coeff Y hY _ (hF (n - p)) p)

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
