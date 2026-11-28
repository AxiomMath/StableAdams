module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.StructureMapNaturality
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level sequences of based self-maps and the iterates `q^j`

* `gSeq h`: for based self-maps `h j : T → T`, the levelwise pointed maps `Sing (h j)` on level `2j`
  and `Sing Ω(h (j+1))` on level `2j + 1`;
* `qpow`, `qpow_tb`: the iterates `q^j` of a self-map `qb` of `T`, which fix `tb` when `qb` does.
-/

noncomputable section

open CategoryTheory Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory unitInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open TauCeti

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### Level sequences -/

/-- The levelwise maps of a sequence of based self-maps. -/
def gSeq : (h : ℕ → C(Tel, Tel)) → (∀ j, h j tb = tb) → ∀ n, omE n ⟶ omE n
  | h, hh, 0 => ptSingMap (X := TopCat.of Tel) (Y := TopCat.of Tel) (h 0) (hh 0)
  | h, hh, 1 => ptSingMap (loopMap (h 1) (hh 1)) (loopMap_base (h 1) (hh 1))
  | h, hh, n + 2 => gSeq (fun j => h (j + 1)) (fun j => hh (j + 1)) n

/-! ### The `q^j` normalization -/

/-- The iterates `q^j` of a self-map. -/
def qpow (qb : C(Tel, Tel)) : ℕ → C(Tel, Tel)
  | 0 => ContinuousMap.id Tel
  | j + 1 => qb.comp (qpow qb j)

theorem qpow_tb (qb : C(Tel, Tel)) (hqf : qb tb = tb) : ∀ j, qpow qb j tb = tb
  | 0 => rfl
  | j + 1 => by
    change qb (qpow qb j tb) = tb
    rw [qpow_tb qb hqf j, hqf]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
