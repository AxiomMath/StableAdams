module

public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
import StableAdams.AlgebraicTopology.Spectra.Homology.Bockstein.IntegralLine
import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethCellComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral and mod-`p` homology line of an invertible `p`-local spectrum

For an actual tensor inverse `e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)` in the `p`-local homotopy
category `HP p`, there is a unique `d : ℤ` with `H_i(X; R) = 0` (`i ≠ d`), `H_d(X; R) ≃ R`, `H_i(X; k) = 0`
(`i ≠ d`) and `H_d(X; k) ≃ k`. Inputs: `homologyLine_HP` (mod-`p` line, same `e`),
`invertible_homology_fg_R` (finite generation, same `e`), and `integral_line` (Bockstein + cyclic lifting).
-/

open CategoryTheory Limits MonoidalCategory

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.ArithmeticFractureSquare.PLocal
open StableAdams.PLocalPicardGroup.InvertibleSpectra (obP HP invertible_homology_fg_R)

variable (p : ℕ) [Fact p.Prime] {X Y : SymmetricSpectrum}

/-- The full homology line at a degree `d`: integral and mod-`p`. -/
def HomologyLineAt (X : SymmetricSpectrum) (d : ℤ) : Prop :=
  (∀ i, i ≠ d → Subsingleton (Spec.H (R p) i X)) ∧ Nonempty (Spec.H (R p) d X ≃ₗ[R p] R p) ∧
    (∀ i, i ≠ d → Subsingleton (Spec.H (ZMod p) i X)) ∧ Nonempty (Spec.H (ZMod p) d X ≃ₗ[ZMod p] ZMod p)

/-- **The homology line of an invertible `p`-local spectrum** (witness form): for an actual tensor inverse in
`HP p`, there is a unique `d` with `H_*(X; R)` and `H_*(X; k)` both concentrated in degree `d`, as `R` and `k`. -/
theorem invertible_homologyLine (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) :
    ∃! d : ℤ, HomologyLineAt p X d := by
  obtain ⟨d, ⟨⟨hkd⟩, hk, -, -⟩, -⟩ := StableAdams.ConnectiveComplexKTheory.FieldKun.homologyLine_HP p e
  obtain ⟨h0, hR⟩ := integral_line p X d (fun n => (invertible_homology_fg_R p e n).1) hk ⟨hkd.toAddEquiv⟩
  refine ⟨d, ⟨h0, hR, hk, ⟨hkd⟩⟩, fun d' hd' => integral_line_degree_unique p X d d' h0 hd'.2.1⟩

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
