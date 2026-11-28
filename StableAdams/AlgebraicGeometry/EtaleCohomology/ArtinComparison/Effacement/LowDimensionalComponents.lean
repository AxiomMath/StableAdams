module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.DimensionLEOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher killing for algebras finite over `ℂ[x₀]`

**`higherKill_specStr_line`**: `HigherKill p` on `Spec R` when `R` is finite over `ℂ[x₀]`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- **Curves finite over a line.** -/
theorem higherKill_specStr_line (p : ℕ) [Fact p.Prime] (G : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] R)
    (hG : (G : MvPolynomial (Fin 1) ℂ →+* R).Finite) : HigherKill p (Over.mk (specStr R)) := by
  refine higherKill_of_vanishing _ fun q c => ?_
  let φ := TopCat.isoOfHomeo (X := TopCat.of (AffPt R)) (Y := TopCat.of (Pt (specStr R))) (affPtHomeomorph R)
  change ConstCoh.H (ZMod p) (TopCat.toSSet.obj (TopCat.of (Pt (specStr R)))) (q + 2) at c
  exact (ConstCoh.Hmap_bijective_of_isIso (ZMod p) (TopCat.toSSet.map φ.hom) (q + 2)).1
    ((constCoh_line_finite_two (ZMod p) G hG q _).trans (map_zero _).symm)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
