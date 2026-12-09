module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.CGWH
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.AdjunctionModels
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.HornFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The concrete pullback replacement `Q = R_o L_o`

* `Qo := L_o ⋙ R_o` for the fixed legacy realization–singular adjunction;
* `kanComplex_Qo`: every `Q K` is Kan;
* `singCGWH`: the singular functor restricted to CGWH, right adjoint to the CGWH realization
  (`realCGWHAdj`, the restriction of the baseline adjunction along the full inclusion
  `CGWH ⥤ TopCat`); `QoIso : Q ≅ realCGWH ⋙ singCGWH` (via `θ : L_o ≅ L_b`);
* `preservesFiniteLimits_Qo`: `Q` preserves finite limits (realization into CGWH preserves finite
  limits, where all products are CGWH products, and `singCGWH` is a right adjoint);
* `fibration_Qo_map`: `Q` carries Kan fibrations to Kan fibrations (the two fibration
  statements `topFibration_realization_map`, `fibration_toSSet_map_iff`).
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex SSet.modelCategoryQuillen

/-- `Q = R_o L_o`. -/
noncomputable def Qo : SSet.{u} ⥤ SSet.{u} := Models.CoordinateSimplex.realization ⋙ Models.CoordinateSimplex.toSSet

/-- **Every `Q K` is Kan.** -/
instance kanComplex_Qo (K : SSet.{u}) : SSet.KanComplex (Qo.obj K) :=
  Models.kanComplex_of_iso (Models.alphaOB.app (Models.CoordinateSimplex.realization.obj K)).symm

/-- The full inclusion `CGWH ⥤ TopCat`. -/
noncomputable def cgwhToTop : CGWH.{u} ⥤ TopCat.{u} :=
  weakHausdorff.ι ⋙ CompactlyGenerated.compactlyGeneratedToTop

/-- `CGWH ⥤ TopCat` is fully faithful. -/
noncomputable def cgwhToTopFullyFaithful : cgwhToTop.{u}.FullyFaithful :=
  weakHausdorff.fullyFaithfulι.comp CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop

/-- The singular functor restricted to CGWH. -/
noncomputable def singCGWH : CGWH.{u} ⥤ SSet.{u} := cgwhToTop ⋙ TopCat.toSSet

/-- The CGWH realization followed by the inclusion is the baseline realization. -/
noncomputable def realCGWHToTop : realCGWH.{u} ⋙ cgwhToTop ≅ SSet.toTop.{u} :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- **The restricted adjunction** `realCGWH ⊣ singCGWH`. -/
noncomputable def realCGWHAdj : realCGWH.{u} ⊣ singCGWH.{u} :=
  sSetTopAdj.restrictFullyFaithful (iC := 𝟭 _) (iD := cgwhToTop)
    (Functor.FullyFaithful.id _) cgwhToTopFullyFaithful
    (Functor.leftUnitor _ ≪≫ realCGWHToTop.symm) (Functor.rightUnitor singCGWH).symm

instance : singCGWH.{u}.IsRightAdjoint := realCGWHAdj.isRightAdjoint

/-- `Q ≅ realCGWH ⋙ singCGWH`, through `θ : L_o ≅ L_b`. -/
noncomputable def QoIso : Qo.{u} ≅ realCGWH.{u} ⋙ singCGWH.{u} :=
  Functor.isoWhiskerRight Models.theta Models.CoordinateSimplex.toSSet ≪≫
    Functor.isoWhiskerLeft SSet.toTop Models.alphaOB ≪≫
    Functor.isoWhiskerRight realCGWHToTop.symm TopCat.toSSet

/-- **`Q` preserves finite limits** (up to the canonical isomorphisms). -/
instance preservesFiniteLimits_Qo : PreservesFiniteLimits Qo.{u} :=
  preservesFiniteLimits_of_natIso QoIso.symm

/-- In particular the canonical comparison `Q (lim D) ⟶ lim (Q ∘ D)` is an isomorphism for
every finite diagram (e.g. pullback squares and their projections). -/
instance isIso_Qo_limit_comparison {J : Type} [SmallCategory J] [FinCategory J]
    (D : J ⥤ SSet.{u}) : IsIso (limit.post D Qo.{u}) := inferInstance

/-- **`Q` carries Kan fibrations to Kan fibrations.** -/
theorem fibration_Qo_map {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] : Fibration (Qo.map p) :=
  (Models.CoordinateSimplex.fibration_toSSet_map_iff _).2 (Models.CoordinateSimplex.topFibration_realization_map p)

attribute [local instance] KanQuillen.modelCategory

end StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
