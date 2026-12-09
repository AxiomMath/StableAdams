module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RealizedMayModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLHigherLabels
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLLevelHomotopyEquiv
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Endpoint 2 reduced to the rigid section `E_I^S(GL)` (integral weak equivalence)

* **`weq_cmpDHFun`**: the D-side comparison functor is a Kan–Quillen weak
  equivalence of singular action bars — the levels are the homotopy equivalences `actLevelHE`
  (`isWeakEquivalence_singNerveMap_of_level`), not merely rational isomorphisms;
* `simplyConnectedSpace_of_weq_rev` (generic): simple connectivity pulls back along a cubical weak equivalence;
* `rigidGLU`, **`weq_glMayU_rigidGL`**: `glMayU S = ulift (diag Sing N(|O_J|_S ⋊ GL_J(ℂ)))` is weakly equivalent to
  `ulift (B_sing E_I^S(GL))`, `B(X_S^I × GL_I^+, GL^I × GL_I^+)`;
* **`sc_glMayU_of`**: endpoint 2 follows from simple connectivity of `|rigidGLU I S|`.

Not here: simple connectivity and finite integral homology of the explicit product bar itself.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- **The D-side comparison is a weak equivalence** of singular action bars (levelwise homotopy equivalences). -/
theorem weq_cmpDHFun : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cmpDHFun I S).singNerveMap :=
  isWeakEquivalence_singNerveMap_of_level _
    (fun p => actLevelHE (actDR I S) (rigidGL n (Iv I) (Sv S))
      ((fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier))).toHomotopyEquiv.trans (obDHE I S))
      (labHomeoD I S) p)
    (fun p => actLevelHE_apply (actDR I S) (rigidGL n (Iv I) (Sv S)) (obDHR I S)
      ((continuous_obDH I S).comp (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier))).continuous)
      (labDH I S) (continuous_labDH I S) (obDHR_act I S)
      ((fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier))).toHomotopyEquiv.trans (obDHE I S))
      (fun _ => rfl) (labHomeoD I S) (fun _ => rfl) p)

/-- **Simple connectivity pulls back along a weak equivalence** (generic converse of
`simplyConnectedSpace_of_weq`). -/
theorem simplyConnectedSpace_of_weq_rev {A B : Type 1} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace B] (g : C(A, B)) (hg : StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence g) :
    SimplyConnectedSpace A := by
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨a₀, -⟩ := hg.1 b₀
  have hpc : PathConnectedSpace A :=
    ⟨⟨a₀⟩, fun a a' => hg.2.1 a a' (PathConnectedSpace.joined (g a) (g a'))⟩
  have h1 : Subsingleton (HomotopyGroup (Fin 1) B (g a₀)) :=
    StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected (g a₀)
  have h2 : Subsingleton (HomotopyGroup (Fin 1) A a₀) :=
    (hg.2.2 1 a₀).1.subsingleton
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun a =>
    StableAdams.ArithmeticFractureSquare.PostnikovFibers.subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined a₀ a) 1 h2

/-- The universe-one realization of the rigid section `E_I^S(GL)`. -/
abbrev rigidGLU : SSet.{1} := SSet.uliftFunctor.{1, 0}.obj (rigidGL n (Iv I) (Sv S)).actionCat.singNerve

set_option maxHeartbeats 4000000 in
/-- **The realized May model `glMayU` is weakly equivalent to the rigid section** (through `cmpDHFun`). -/
theorem weq_glMayU_rigidGL :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (show StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S ⟶ rigidGLU I S from
        SSet.uliftFunctor.{1, 0}.map (cmpDHFun I S).singNerveMap) :=
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (weq_cmpDHFun I S)

set_option maxHeartbeats 4000000 in
/-- **Endpoint 2 reduces to the rigid section**: simple connectivity of `|rigidGLU|` gives that of
`|glMayU S|`. -/
theorem sc_glMayU_of [SimplyConnectedSpace (SSet.toTop.obj (rigidGLU I S))] :
    SimplyConnectedSpace (SSet.toTop.obj (StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S)) :=
  simplyConnectedSpace_of_weq_rev
    (SSet.toTop.map (show StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S ⟶ rigidGLU I S from
      SSet.uliftFunctor.{1, 0}.map (cmpDHFun I S).singNerveMap)).hom
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
      (weq_glMayU_rigidGL I S))

end StableAdams.ArithmeticFractureSquare.DiskSphere
