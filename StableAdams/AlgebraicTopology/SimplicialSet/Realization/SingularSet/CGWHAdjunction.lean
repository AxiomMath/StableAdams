module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.RealizationReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization and singular simplices

Geometric realization `|−| : SSet ⥤ CGWH` (`SimplicialModelFunctionComplex.realCGWH`, valued in compactly generated weak
Hausdorff spaces, the topological category of `gamma-spaces`) and the singular simplices
functor `Sing : CGWH ⥤ SSet` (`ProperModelDerivedPullback.singCGWH`), with the adjunction `|−| ⊣ Sing`
(`ProperModelDerivedPullback.realCGWHAdj`, the restriction of Mathlib's `sSetTopAdj`).
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.Conventions

/-- Realization into CGWH. -/
noncomputable abbrev realization : SSet.{u} ⥤ SimplicialModelFunctionComplex.CGWH.{u} := SimplicialModelFunctionComplex.realCGWH

/-- Singular simplices of a CGWH space. -/
noncomputable abbrev sing : SimplicialModelFunctionComplex.CGWH.{u} ⥤ SSet.{u} := ProperModelDerivedPullback.singCGWH

/-- The realization–singular adjunction. -/
noncomputable abbrev adjunction : realization.{u} ⊣ sing.{u} := ProperModelDerivedPullback.realCGWHAdj

/-- The underlying space of `|K|` is Mathlib's realization `SSet.toTop.obj K`. -/
noncomputable abbrev realization_toTop : realization.{u} ⋙ ProperModelDerivedPullback.cgwhToTop ≅ SSet.toTop.{u} :=
  ProperModelDerivedPullback.realCGWHToTop

end StableAdams.GammaSpaceHomotopyTheory.Conventions
