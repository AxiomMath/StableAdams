module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.PLocal
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.PLocalAdamsOperation
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.LineClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MapStrictification
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope

@[expose] public section

/-!
# Composites of the multipliers; the integral Bott spectrum in telescope form

For based self-maps `m j` of `T` and a Bott map `βp` constant on the wedge:

* `mprod`, `mprod_tb`: the composites `m_{j-1} ∘ ⋯ ∘ m₀`, which fix `tb`;
* `XI`: the telescope spectrum `XV` with identity multipliers.
-/

noncomputable section

open CategoryTheory Limits Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SpecRect
open TauCeti
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### Composites of the multipliers -/

/-- `m_{j-1} ∘ ⋯ ∘ m₀`. -/
def mprod (m : ℕ → C(Tel, Tel)) : ℕ → C(Tel, Tel)
  | 0 => ContinuousMap.id Tel
  | j + 1 => (m j).comp (mprod m j)

theorem mprod_tb (m : ℕ → C(Tel, Tel)) (hm : ∀ j, m j tb = tb) : ∀ j, mprod m j tb = tb
  | 0 => rfl
  | j + 1 => by
    change m j (mprod m j tb) = tb
    rw [mprod_tb m hm j, hm]

/-! ### The integral Bott spectrum as a telescope -/

section Map

variable (βp : C(Grass 1 2 × Tel, Tel)) (hP : ∀ x, βp (P0, x) = tb) (hT : ∀ y, βp (y, tb) = tb)
  (m : ℕ → C(Tel, Tel)) (hm : ∀ j, m j tb = tb) (ℓ : ℕ → ℕ)
  (hβf : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
    kzeroTelEquivS.symm (⟦βp.comp ((ContinuousMap.id (Grass 1 2)).prodMap F)⟧ : TCls (Grass 1 2 × X)) =
      bottExt (kzeroTelEquivS.symm (⟦F⟧ : TCls X)))
  (hmf : ∀ (j : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
    kzeroTelEquivS.symm (⟦(m j).comp F⟧ : TCls X) = ℓ j • kzeroTelEquivS.symm (⟦F⟧ : TCls X))

/-- The integral Bott spectrum in telescope form. -/
abbrev XI : Spectrum.{0} := XV βp hP hT (fun _ => ContinuousMap.id Tel) (fun _ => rfl)

end Map

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
