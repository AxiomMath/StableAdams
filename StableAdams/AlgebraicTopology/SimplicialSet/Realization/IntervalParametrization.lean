module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RealizedHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two interval parametrizations of `|Δ[1]|` agree

`StableAdams.ArithmeticFractureSquare.SingRealHomotopy.intervalHomeo` goes through Mathlib's `|Δ[1]| ≅ TopCat.I`;
`StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo` goes through the set-model standard simplex.
-/

open CategoryTheory Simplicial

universe u

theorem StableAdams.ArithmeticFractureSquare.SingRealHomotopy.intervalHomeo_eq_spectrum (t : unitInterval) :
    StableAdams.ArithmeticFractureSquare.SingRealHomotopy.intervalHomeo.{u} t = StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo.{u} t := by
  apply (SimplexCategory.toTopHomeo ⦋1⦌).injective
  apply Convexity.StdSimplex.homeomorphI.injective
  refine Eq.trans (b := t) ?_ ?_
  · change TopCat.I.homeomorph (SSet.stdSimplex.toTopObjIsoI.hom
      (SSet.stdSimplex.toTopObjIsoI.inv (TopCat.I.homeomorph.symm t))) = _
    rw [CategoryTheory.Iso.inv_hom_id_apply, Homeomorph.apply_symm_apply]
  · symm
    change Convexity.StdSimplex.homeomorphI (Homeomorph.ulift
      ((SSet.toTopSimplex.{u}.app ⦋1⦌).hom ((SSet.toTopSimplex.{u}.app ⦋1⦌).inv
        ((SimplexCategory.toTopSet ⦋1⦌).symm (stdSimplexHomeomorphUnitInterval.symm t))))) = t
    rw [CategoryTheory.Iso.inv_hom_id_apply]
    change Convexity.StdSimplex.homeomorphI ((Convexity.StdSimplex.toStdSimplexSet _).symm
      (stdSimplexHomeomorphUnitInterval.symm t)) = t
    rw [Convexity.StdSimplex.homeomorphI_toStdSimplexSet_symm, Homeomorph.apply_symm_apply]
