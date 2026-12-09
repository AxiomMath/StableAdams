module

public import StableAdams.AlgebraicTopology.Picard.PLocal.SmashInverse
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldUnitComponent
import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Grouplike
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardCoreUnitCoordinate StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev F4Core (p : ℕ) := K (Pp p) (hmP p)
private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q

set_option maxHeartbeats 1000000 in
theorem originalF4CoreVertex_unit (p : ℕ)
    (u : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hu : InvertibleComponents.Unit (qP (Pp p) (hmP p)) u) :
    InvertiblePresentation.Unit (Pp p) (hmP p)
      (coreVertex (Pp p) (hmP p) u).val.val := by
  let F := InvertiblePresentation.coreProjection (Pp p)
  let hp := InvertiblePresentation.core_left (Pp p) (hmP p)
  let hm := InvertiblePresentation.core_monoidal (Pp p) (hmP p)
  let f := InvertibleGroupLike.inclusion F hp hm
  let hf := InvertibleGroupLike.inclusion_over F hp hm
  let G := qP (Pp p) (hmP p)
  let v := coreVertex (Pp p) (hmP p) u
  let i := (InvertibleMaps.fibreMap F G f hf 1).app (op ⦋0⦌) u
  have hi : InvertibleComponents.Unit F i := InvertibleMaps.unit_map F G hp f hf u hu
  have h : InvertiblePresentation.unitVertex (Pp p) (hmP p) v.val.val = i := by
    apply Subtype.ext
    apply Subtype.ext
    change v.val.val.val = _
    rfl
  change InvertibleComponents.Unit F (InvertiblePresentation.unitVertex (Pp p) (hmP p) v.val.val)
  exact h.symm ▸ hi

theorem originalF4FoldedUnit_mark_component (p : ℕ) (D V : CofSp)
    (eval : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (z : F4Core p _⦋0⦌)
    (hz : z.val.val = vtx p ((pushA fold2).obj (pairFam D V)))
    (u : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hu : InvertibleComponents.Unit (qP (Pp p) (hmP p)) u) :
    SSet.π₀.mk z = SSet.π₀.mk (coreVertex (Pp p) (hmP p) u) := by
  obtain ⟨B, hB⟩ := vtx_surjective p (coreVertex (Pp p) (hmP p) u).val.val
  exact originalF4FoldedUnit_component p D V eval hz B hB.symm
    (hB.symm ▸ originalF4CoreVertex_unit p u hu)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
