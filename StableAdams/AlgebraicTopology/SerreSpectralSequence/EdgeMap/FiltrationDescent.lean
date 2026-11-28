module

public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplex
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descending a chain one filtration step

Let `Fl` be a filtration of a chain complex `C`. Write `E^{r+1}_{a,m}` for the page with index `r`
(`E Fl r a m`).

* `exists_descend_one`: if `E¹_{a,m} = 0`, every `w ∈ F_a C_m` with `dw ∈ F_{a-1}` is `w' + dz`
  with `w' ∈ F_{a-1}` and `z ∈ F_a`.
-/

universe u

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable {R : Type u} [Ring R] {C D : ChainComplex (ModuleCat.{u} R) ℕ}

section Descend

variable {Fl : Filtration C}

/-- A vanishing first page lets a chain descend one filtration step without changing its
boundary. -/
lemma exists_descend_one {a : ℤ} {m : ℕ} (hE : ∀ e : E Fl 0 a m, e = 0) {w : C.X m}
    (hw : w ∈ Fl.F a m) (hdw : dO C m w ∈ Fl.F (a - 1) (m - 1)) :
    ∃ w' ∈ Fl.F (a - 1) m, ∃ z ∈ Fl.F a (m + 1), w = w' + dI C m z := by
  have hZ : w ∈ Zr Fl (0 + 1) a m := ⟨hw, by simpa using hdw⟩
  have h0 := hE (mkE Fl w hZ)
  rw [mkE_eq_zero] at h0
  obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.mp h0
  obtain ⟨z, hz, rfl⟩ := ht
  exact ⟨y, hy.1, z, by simpa using hz.1, hyt.symm⟩

end Descend

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
