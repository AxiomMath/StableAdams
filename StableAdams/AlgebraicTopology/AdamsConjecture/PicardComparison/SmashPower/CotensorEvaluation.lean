module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Restriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.SimplexEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

abbrev nativePowerCotensor (X : PtSSet.{u})
    [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] (q n : ℕ) :=
  ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) n)

theorem nativePowerCotensorRetag_read (Y : PtSSet.{0}) (q : ℕ) {a b : ℕ} (h : a = b)
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj (Δ[q] : SSet.{0})).obj U)
    (v : (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower Y a)).obj U)
    (z : simplexParameter U.unop.len) :
    let C := fun n ↦ ptCotensor (Δ[q] : SSet.{0}) (maySingularPower Y n)
    nativeSimplexRead Y U b
      ((evalAt U t).toFun (((eqToHom (congrArg C h)).app U).toFun v)) z =
      h ▸ nativeSimplexRead Y U a ((evalAt U t).toFun v) z := by
  subst b
  rfl

theorem nativePowerCotensorRestriction_apply {K L : SSet.{0}} (f : K ⟶ L)
    {A : PtSSet.{0}} (U : SimplexCategoryᵒᵖ) (t : (plus.obj K).obj U)
    (v : (ptCotensor L A).obj U) :
    (evalAt U t).toFun (((cotensorRestriction f A).app U).toFun v) =
      (evalAt U (((plus.map f).app U).toFun t)).toFun v :=
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
