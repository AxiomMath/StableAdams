module

public import StableAdams.AlgebraicTopology.Picard.PLocal.SmashInverse
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.UnitCoreVertex
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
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
theorem originalF4FoldedCoreMark (p : ℕ) (D V : CofSp)
    (eval : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (u : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hu : InvertibleComponents.Unit (qP (Pp p) (hmP p)) u) :
    ∃ z : F4Core p _⦋0⦌,
      z.val.val = vtx p ((pushA fold2).obj (pairFam D V)) ∧
      SSet.π₀.mk z = SSet.π₀.mk (coreVertex (Pp p) (hmP p) u) := by
  let := (hmP p).1.1
  let : (InvertibleFiberCore.presentationFibre (Pp p)).Quasicategory := by
    rw [InvertibleFiberCore.presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (Pp p) (CoCart.vtx 1)
  let F := (pushA fold2).obj (pairFam D V)
  let T := (fib1 (C := CofSp)).obj F
  let i : T ≅ V ⊗ D := eqToIso (fib1_fold_pair D V) ≪≫ whiskerLeftIso D (ρ_ V) ≪≫ β_ D V
  have h : IsInvertible p (vtx p F) :=
    (isInvertible_vtx_iff_smash p F).2
      ⟨𝟙_ CofSp, ⟨(Qp p).mapIso (ρ_ T ≪≫ i) ≪≫ eval⟩⟩
  let z : F4Core p _⦋0⦌ := Core.cv ⟨vtx p F, (TermFam.mem_full_zero_iff _).2 h⟩
  exact ⟨z, rfl, originalF4FoldedUnit_mark_component p D V eval z rfl u hu⟩

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
