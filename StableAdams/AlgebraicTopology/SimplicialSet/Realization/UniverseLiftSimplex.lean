module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Presheaf
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

theorem simplexIso_parameter (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) :
    (simplexIso.{u, 0}.hom.app ⦋n⦌)
        (SSet.toTop.map (stdSimplexULiftIso.{u, 0}.inv.app ⦋n⦌) (stdSimplexHomeo.{u} n t)) =
      ULift.up (stdSimplexHomeo.{0} n t) := by
  let σ := SSet.toTop.{u}.mapIso (stdSimplexULiftIso.{u, 0}.app ⦋n⦌)
  let y := stdSimplexHomeo.{u} n t
  have hσ : σ.hom (σ.inv y) = y :=
    ConcreteCategory.congr_hom σ.inv_hom_id y
  have hy : (SSet.toTopSimplex.{u}.hom.app ⦋n⦌) y = (SimplexCategory.toTopSet ⦋n⦌).symm t :=
    (TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app ⦋n⦌)).apply_symm_apply
      ((SimplexCategory.toTopSet ⦋n⦌).symm t)
  change TopCat.uliftFunctor.{u, 0}.map (SSet.toTopSimplex.{0}.inv.app ⦋n⦌)
      (ULift.up (ULift.up (((SSet.toTopSimplex.{u}.hom.app ⦋n⦌) (σ.hom (σ.inv y))).down))) = _
  rw [hσ, hy]
  rfl

theorem realULiftHomeo_simplex (K : SSet.{0}) {n : ℕ} (x : K _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    realULiftHomeo.{u, 0} K (simplex (K := SSet.uliftFunctor.{u, 0}.obj K) (ULift.up x) t) =
      simplex x t := by
  let j : K.Elementsᵒᵖ := op (K.elementsMk (op ⦋n⦌) x)
  let i : (Δ[n] : SSet.{0}) ⟶ K := SSet.yonedaEquiv.symm x
  have hi : (coconeOfRepresentable.{0} K).ι.app j = i := rfl
  have h := IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimit₁.{u, 0} K) (isColimit₂.{u, 0} K) (dIso.{u, 0} K) j
  change SSet.toTop.map (SSet.uliftFunctor.{u, 0}.map ((coconeOfRepresentable K).ι.app j)) ≫
      (realULiftIso.{u, 0} K).hom =
    simplexIso.{u, 0}.hom.app ⦋n⦌ ≫
      TopCat.uliftFunctor.{u, 0}.map (SSet.toTop.map ((coconeOfRepresentable K).ι.app j)) at h
  rw [hi] at h
  let a := SSet.toTop.map (stdSimplexULiftIso.{u, 0}.inv.app ⦋n⦌) (stdSimplexHomeo.{u} n t)
  let x' : (SSet.uliftFunctor.{u, 0}.obj K) _⦋n⦌ := ULift.up x
  have hs : stdSimplexULiftIso.{u, 0}.inv.app ⦋n⦌ ≫ SSet.uliftFunctor.{u, 0}.map i =
      SSet.yonedaEquiv.symm x' := by
    ext U f
    rfl
  have hleft : SSet.toTop.map (SSet.uliftFunctor.{u, 0}.map i) a =
      simplex (K := SSet.uliftFunctor.{u, 0}.obj K) x' t := by
    calc
      _ = SSet.toTop.map (stdSimplexULiftIso.{u, 0}.inv.app ⦋n⦌ ≫ SSet.uliftFunctor.{u, 0}.map i)
          (stdSimplexHomeo.{u} n t) := by
        rw [SSet.toTop.map_comp]
        rfl
      _ = SSet.toTop.map (SSet.yonedaEquiv.symm x') (stdSimplexHomeo.{u} n t) :=
        congrArg (fun f ↦ SSet.toTop.map f (stdSimplexHomeo.{u} n t)) hs
      _ = _ := (simplex_apply x' t).symm
  have hright : TopCat.uliftFunctor.{u, 0}.map (SSet.toTop.map i)
      ((simplexIso.{u, 0}.hom.app ⦋n⦌) a) = ULift.up (simplex x t) := by
    rw [simplexIso_parameter, simplex_apply]
    rfl
  have hp := ConcreteCategory.congr_hom h a
  change (realULiftIso.{u, 0} K).hom (SSet.toTop.map (SSet.uliftFunctor.{u, 0}.map i) a) =
    TopCat.uliftFunctor.{u, 0}.map (SSet.toTop.map i) ((simplexIso.{u, 0}.hom.app ⦋n⦌) a) at hp
  rw [hleft, hright] at hp
  exact congrArg ULift.down hp

end StableAdams.EvenPicardSpectrum.MayRectification
