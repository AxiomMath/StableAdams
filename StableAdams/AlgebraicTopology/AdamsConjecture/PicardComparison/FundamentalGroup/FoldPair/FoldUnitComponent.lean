module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import StableAdams.AlgebraicTopology.Picard.PLocal.FiberEquivalence
import StableAdams.AlgebraicTopology.Picard.PLocal.SmashInverse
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

private abbrev foldFamily (D V : CofSp) := (pushA fold2).obj (pairFam D V)

set_option maxHeartbeats 1000000 in
theorem originalF4FoldedUnit_component (p : ℕ) (D V : CofSp)
    (eval : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    {z w : F4Core p _⦋0⦌}
    (hz : z.val.val = vtx p (foldFamily D V))
    (B : SObj CofSp 1) (hw : w.val.val = vtx p B)
    (hU : InvertiblePresentation.Unit (Pp p) (hmP p) (vtx p B)) :
    SSet.π₀.mk z = SSet.π₀.mk w := by
  let := (hmP p).1.1
  let : (InvertibleFiberCore.presentationFibre (Pp p)).Quasicategory := by
    rw [InvertibleFiberCore.presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (Pp p) (CoCart.vtx 1)
  let A := foldFamily D V
  let hV : (fib1 (C := CofSp)).obj A ≅ D ⊗ V :=
    eqToIso (fib1_fold_pair D V) ≪≫ whiskerLeftIso D (ρ_ V)
  let h₁ : (Qp p).obj ((fib1 (C := CofSp)).obj A) ≅
      (Qp p).obj ((fib1 (C := CofSp)).obj unitFam) :=
    (Qp p).mapIso hV ≪≫ (Qp p).mapIso (β_ D V) ≪≫ eval ≪≫
      ((Qp p).mapIso (eqToIso fib1_unitFam)).symm
  obtain ⟨h₂⟩ := unit_vtx_cases p B hU emptyFam
  obtain ⟨h₃⟩ := (w1_iso_iff p A unitFam).2 ⟨h₁⟩
  change SSet.π₀.mk (Core.cv z.val) = SSet.π₀.mk (Core.cv w.val)
  exact (core_components_iso p z.val w.val A B hz hw).2 ⟨h₃ ≪≫ h₂.symm⟩

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
