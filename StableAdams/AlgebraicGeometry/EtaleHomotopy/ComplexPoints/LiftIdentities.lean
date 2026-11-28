module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.BetaTarget
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.Lift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The maps of the `β` identity of the lifted comparison

For a simplicial complex scheme `Xo` and a coefficient functor `C`:

* `ptsToSingC`: `X(ℂ)_C ⟶ (Sing X(ℂ)^top)_C`, induced by the inclusion of the discrete complex
  points as constant singular simplices (`constSingular`), followed by the canonical map of
  `C(diag Sing P(Xo))` into the homotopy limit of the constant diagram (`constTarget`);
* `betaTilde`: `β̃ = Map(ét_C(Spec ℂ), β)`;
* `pointProj`: `Y ⟶ Map(ét_C(Spec ℂ), Y)`, induced by the projection of `ét_C(Spec ℂ)` to a point
  (`curry (snd _ _)`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open MonoidalClosed

namespace StableAdams.EtaleHomotopyType

namespace EtaLift

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover HoLim StableAdams.AlgebraicPermutativeCategories.EtGamma

variable (Xo : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))]
  (C : SSet.{0} ⥤ SSet.{0}) [C.LaxMonoidal]

/-- The `β`-side composite `C(Xo(ℂ)) ⟶ (Sing Xo(ℂ)^top)_C`: constant singular simplices, then the
canonical map into the homotopy limit of the constant diagram. -/
def ptsToSingC : SSet.uliftFunctor.{1, 0}.obj (C.obj (pts Xo)) ⟶ singTargetC ℂ C Xo :=
  SSet.uliftFunctor.map (C.map (constSingular.app Xo)) ≫ constTarget (Ω := ℂ) C Xo ≫
    (holim _).map (Functor.constComp _ _ C).hom

/-- `β̃ = Map(ét_C(Spec ℂ), β)`. -/
def betaTilde : (ihom (etC ℂ C (constSpec ℂ))).obj (setC ℂ C Xo) ⟶
    (ihom (etC ℂ C (constSpec ℂ))).obj (singTargetC ℂ C Xo) :=
  (ihom _).map (betaC ℂ C Xo)

/-- The map `Y ⟶ Map(ét_C(Spec ℂ), Y)` induced by the projection of `ét_C(Spec ℂ)` to a point. -/
def pointProj (Y : SSet.{1}) : Y ⟶ (ihom (etC ℂ C (constSpec ℂ))).obj Y :=
  curry (SemiCartesianMonoidalCategory.snd _ _)

end EtaLift

end StableAdams.EtaleHomotopyType
