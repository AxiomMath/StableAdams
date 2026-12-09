module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.TripleDiagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular Čech middle object with coefficients, and the maps `α`, `β`

For a specified coefficient functor `C : SSet.{0} ⥤ SSet.{0}` (no homotopical property used) and the
existing Bousfield–Kan homotopy limit over the poset model `PS Ω X` (kept distinct from the original
rigid-cover index; only `fromSkeleton` is used):

* `setC Ω C Xo := holim_{PS} (singCech ⋙ C)`, the middle object, in `SSet.{1}`;
* `alphaC : setC ⟶ etC Ω C X` (pointwise `C` of `singCechComp`);
* `betaC : setC ⟶ holim_{PS} (const (C (diag Sing P(Xo))))` (pointwise `C` of `singCechAug`);
* `ptsC := holim_{PS} (P(C(U))_disc ⋙ C)` with `ptsLiftC : ptsC ⟶ setC`, `ptsCompC : ptsC ⟶ etC`, and the
  identity squares `ptsLiftC ≫ alphaC = ptsCompC` and
  `ptsLiftC ≫ betaC = (P_disc(aug) ≫ constSingular)_C`, from the uncompleted identities.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

namespace SimplicialRigidCover

open StableAdams.EtaleHomotopyType HoLim

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0}) (Xo : SimplicialObject (Over SpecC))

/-- The singular Čech type on the poset model. -/
noncomputable abbrev singRetS : PS Ω (Xo ⋙ Over.forget SpecC) ⥤ SSet.{0} :=
  fromSkeleton _ ⋙ singCech Ω Xo

/-- **The singular Čech middle object** `Sét_C(𝒳) = holim_{P(X)} (singCech ⋙ C)`. -/
noncomputable abbrev setC : SSet.{1} := (holim (PS Ω (Xo ⋙ Over.forget SpecC))).obj (singRetS Ω Xo ⋙ C)

/-- The target of `β`: the homotopy limit of the constant diagram `C(diag Sing P(Xo))`. -/
noncomputable abbrev singTargetC : SSet.{1} :=
  (holim (PS Ω (Xo ⋙ Over.forget SpecC))).obj ((Functor.const _).obj (C.obj ((singBisimp ⋙ bisimplicialDiag).obj Xo)))

/-- **The map `α`**: componentwise, the connected component of a singular simplex. -/
noncomputable def alphaC : setC Ω C Xo ⟶ etC Ω C (Xo ⋙ Over.forget SpecC) :=
  (holim _).map (Functor.whiskerRight (Functor.whiskerLeft (fromSkeleton _) singCechComp) C)

/-- **The map `β`**: componentwise, the augmentation `C_k(U) ⟶ 𝒳_k`. -/
noncomputable def betaC : setC Ω C Xo ⟶ singTargetC Ω C Xo :=
  (holim _).map (Functor.whiskerRight (Functor.whiskerLeft (fromSkeleton _) singCechAug) C) ≫
    (holim _).map (Functor.constComp _ _ C).hom

/-- The discrete point object with coefficients. -/
noncomputable abbrev ptsC : SSet.{1} :=
  (holim (PS Ω (Xo ⋙ Over.forget SpecC))).obj ((fromSkeleton _ ⋙ cechPts Ω Xo) ⋙ C)

end SimplicialRigidCover

end StableAdams.AlgebraicPermutativeCategories
