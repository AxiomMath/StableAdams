module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.BaseSliceNormalization
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.Singular
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.PLocal
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MapStrictification
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.LineClass

@[expose] public section

/-!
# The Bott map `qb ∘ βp`

For a self-map `qb` of `T` fixing `tb` and a Bott map `βp` constant on the wedge, the composite
`βq = qb ∘ βp` is again constant on the wedge (`βq_P`, `βq_T`).
-/

noncomputable section

open CategoryTheory Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory unitInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SpecRect
open TauCeti

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

section Maps

variable (q : ℕ) (hq : 1 ≤ q) (Ψb qb : C(Tel, Tel)) (βp : C(Grass 1 2 × Tel, Tel)) (hΨ : Ψb tb = tb)
  (hqf : qb tb = tb) (hP : ∀ x, βp (P0, x) = tb) (hT : ∀ y, βp (y, tb) = tb)
  (m : ℕ → C(Tel, Tel)) (hm : ∀ j, m j tb = tb) (ℓ : ℕ → ℕ)
  (hΨf : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X]
    (F : C(X, Tel)), (⟦Ψb.comp F⟧ : TCls X) = psiT q ⟦F⟧)
  (hβf : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
    kzeroTelEquivS.symm (⟦βp.comp ((ContinuousMap.id (Grass 1 2)).prodMap F)⟧ : TCls (Grass 1 2 × X)) =
      bottExt (kzeroTelEquivS.symm (⟦F⟧ : TCls X)))
  (hqfo : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
    kzeroTelEquivS.symm (⟦qb.comp F⟧ : TCls X) = q • kzeroTelEquivS.symm (⟦F⟧ : TCls X))
  (hmf : ∀ (j : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
    kzeroTelEquivS.symm (⟦(m j).comp F⟧ : TCls X) = ℓ j • kzeroTelEquivS.symm (⟦F⟧ : TCls X))

/-- `qb ∘ βp`. -/
abbrev βq : C(Grass 1 2 × Tel, Tel) := qb.comp βp

include hqf hP in
theorem βq_P (x : Tel) : βq qb βp (P0, x) = tb := by
  change qb (βp (P0, x)) = tb
  rw [hP, hqf]

include hqf hT in
theorem βq_T (y : Grass 1 2) : βq qb βp (y, tb) = tb := by
  change qb (βp (y, tb)) = tb
  rw [hT, hqf]

end Maps

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
