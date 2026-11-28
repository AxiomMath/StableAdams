module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.LevelDependent
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.StructureMapNaturality
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope Bott spectrum and the prime-to-`p` factorial multipliers

For based self-maps `m j` of `T` and a Bott map `βp` constant on the wedge:

* `βV`, `βV_P`, `βV_T`: the level-dependent Bott maps `m j ∘ βp`, again constant on the wedge;
* `XV = omSpecV (m j ∘ βp)`: the telescope spectrum;
* `ellP`, `mP`, `mP_tb`: the prime-to-`p` factorials `ℓ j = ordCompl[p] (j!)` and chosen based
  self-maps of `T` acting by them on `K⁰` (`qBased`).
-/

noncomputable section

open CategoryTheory Limits Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

section V

variable (βp : C(Grass 1 2 × Tel, Tel)) (hP : ∀ x, βp (P0, x) = tb) (hT : ∀ y, βp (y, tb) = tb)
  (m : ℕ → C(Tel, Tel)) (hm : ∀ j, m j tb = tb)

/-- The level-dependent Bott maps `m j ∘ βp`. -/
abbrev βV (j : ℕ) : C(Grass 1 2 × Tel, Tel) := (m j).comp βp

include hP hm in
theorem βV_P (j : ℕ) (x : Tel) : βV βp m j (P0, x) = tb := by
  change m j (βp (P0, x)) = tb
  rw [hP, hm]

include hT hm in
theorem βV_T (j : ℕ) (y : Grass 1 2) : βV βp m j (y, tb) = tb := by
  change m j (βp (y, tb)) = tb
  rw [hT, hm]

/-- The telescope spectrum. -/
abbrev XV : Spectrum.{0} := omSpecV (βV βp m) (βV_P βp hP m hm) (βV_T βp hT m hm)

variable (d : ℤ)

variable (ℓ : ℕ → ℕ)
  (hmf : ∀ (j : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
    kzeroTelEquivS.symm (⟦(m j).comp F⟧ : TCls X) = ℓ j • kzeroTelEquivS.symm (⟦F⟧ : TCls X))

end V

/-! ### The prime-to-`p` factorials -/

/-- The prime-to-`p` part of `j!`. -/
def ellP (p j : ℕ) : ℕ := ordCompl[p] (Nat.factorial j)

/-- Based self-maps of `T` acting by the prime-to-`p` factorials. -/
def mP (p j : ℕ) : C(Tel, Tel) := Classical.choose (qBased (ellP p j))

theorem mP_tb (p j : ℕ) : mP p j tb = tb := (Classical.choose_spec (qBased (ellP p j))).2

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
