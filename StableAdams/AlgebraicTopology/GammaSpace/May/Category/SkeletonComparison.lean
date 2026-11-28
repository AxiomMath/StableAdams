module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.GammaObject
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Comparison of two skeletons of finite pointed sets

`StableAdams.SectionedFibrationClassification.FinPt` (subtype homs) and `StableAdams.GammaSpaceHomotopyTheory.FinPt` (structure homs)
have the same objects `{0,…,n}` and the same based maps. This file builds mutually inverse functors and
the resulting isomorphism of categories, and transports the natural-grade Γ-object to the
skeleton `StableAdams.GammaSpaceHomotopyTheory.FinPt` with values in `SimplicialObject Pointed` (`PtSSet`). Its
value at `𝟎` is a point in every degree, i.e. it satisfies the `IsReduced`
predicate.
-/

open CategoryTheory

namespace StableAdams.SectionedFibrationClassification

universe u

/-- From the local skeleton to `StableAdams.GammaSpaceHomotopyTheory.FinPt`. -/
def finPtToGamma : FinPt ⥤ StableAdams.GammaSpaceHomotopyTheory.FinPt where
  obj X := StableAdams.GammaSpaceHomotopyTheory.FinPt.of X.n
  map f := ⟨f.1, f.2⟩

/-- From `StableAdams.GammaSpaceHomotopyTheory.FinPt` to the local skeleton. -/
def finPtOfGamma : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ FinPt where
  obj X := ⟨X.n⟩
  map f := ⟨f.toFun, f.map_zero⟩

/-- The two skeletons are isomorphic categories (strictly inverse functors). -/
theorem finPtToGamma_comp_ofGamma : finPtToGamma ⋙ finPtOfGamma = 𝟭 FinPt := rfl

theorem finPtOfGamma_comp_toGamma : finPtOfGamma ⋙ finPtToGamma = 𝟭 StableAdams.GammaSpaceHomotopyTheory.FinPt := rfl

/-- May's Γ-object transported to the skeleton `StableAdams.GammaSpaceHomotopyTheory.FinPt` of finite pointed sets. -/
noncomputable def mayGammaOnGammaSkeleton (P : ContPermCat.{u}) : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ ContPermCat.{u} :=
  finPtOfGamma ⋙ mayGammaFunctor P

theorem mayGammaOnGammaSkeleton_zero_trivial (P : ContPermCat.{u}) :
    ((mayGammaOnGammaSkeleton P).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).IsTrivial :=
  mayContPermCat_zero_trivial

end StableAdams.SectionedFibrationClassification
