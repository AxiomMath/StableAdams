module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.ComparisonWeakEquivalence
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityLowering
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiberOverPoint
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetractionLowering
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidRetractionMayMap
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTypeSquare
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.ModP.Et
  StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

/-!
# Clause (1) for the actual topological `GL(𝒟)` object

At a positive grade `I`, for every rigid section `S`, through the actual squares

`|E(I, S)| ← |glMayU S| → |GU(WtopGL)(S)|` over `|E(I, ∅)| ← |glMayU 0| → |GU(WtopGL)(0)|`

(`mayCmp_sq`: `cmpDH_retr` with `retrDR_eq_realLower`; `mayGU_sq`: `glMayToGU_lower`), whose vertical
maps are weak equivalences, **`topGL_fibType`**: every homotopy fibre of the zero-section projection
`π_I^S = |retr| : |E_I^S| → |E_I^0|` of `glDiskRigidSections (singularAnalyticRealization 𝟭)` is weakly equivalent to `∏_t V_t`, `V_t = 𝕊^{2 i_t}` for
`t ∈ S` (`sphSet`), a point otherwise.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop

variable {n : ℕ} (I : Vec n)

/-- The universe-one singular nerve of realized lowering `S → T` on the rigid May model. -/
abbrev mayLowerU (S T : RS n) : glMayU (I := I) S ⟶ glMayU (I := I) T :=
  SSet.uliftFunctor.{1, 0}.map (realLower dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _)
    realizedDGL_pointedLabels (whY_realizedDGL n _) (whM_realizedDGL n _) (nz T.carrier) (nz S.carrier)).singNerveMap

/-- The comparison `glMayU S → E(I, S)`. -/
abbrev mayCmpU (S : RS n) : glMayU (I := I) S ⟶ rigidGLU I S :=
  SSet.uliftFunctor.{1, 0}.map (cmpDHFun I S).singNerveMap

/-- **The May comparison square**: `glMayU S → E(I, S)` intertwines the realized lowering with rigid
retraction `rigidRetrGL`. -/
theorem mayCmp_sq (S T : RS n) :
    mayCmpU I S ≫ SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := Iv I) (Sv S) (Sv T)) =
      mayLowerU I S T ≫ mayCmpU I T := by
  have e1 : (cmpDHFun I S).singNerveMap ≫ (retrGLF I S T).singNerveMap =
      (retrDR I S T).singNerveMap ≫ (cmpDHFun I T).singNerveMap := by
    rw [← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp, cmpDH_retr]
  rw [retrDR_eq_realLower] at e1
  exact ((SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans (congrArg SSet.uliftFunctor.{1, 0}.map e1)).trans
    (SSet.uliftFunctor.{1, 0}.map_comp _ _)

/-- **The `GL^{top}` square**: `glMayToGU` intertwines the realized lowering with the actual retraction. -/
theorem mayGU_sq (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    glMayToGU S hc ≫ (GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).map (retr h) =
      mayLowerU I S T ≫ glMayToGU T hc :=
  glMayToGU_lower I hc h

theorem toTop_sq {A B C D : SSet.{1}} {f : A ⟶ B} {g : C ⟶ D} {a : A ⟶ C} {c : B ⟶ D} (h : a ≫ g = f ≫ c) :
    (SSet.toTop.map g).hom.comp (SSet.toTop.map a).hom = (SSet.toTop.map c).hom.comp (SSet.toTop.map f).hom := by
  have := congrArg (fun k => (SSet.toTop.map k).hom) h
  simpa only [Functor.map_comp, TopCat.hom_comp] using this

theorem sv_zero : Sv (zeroRS n) = ∅ := by
  ext t
  simp [Sv, zeroRS, Fin.succ_ne_zero]

/-- **Clause (1) for the actual topological `GL(𝒟)` object**: at a positive grade, every homotopy fibre of the
zero-section projection `|E_I^S| → |E_I^0|` of `glDiskRigidSections (singularAnalyticRealization 𝟭)` is weakly equivalent to `∏_t V_t`
(`V_t = 𝕊^{2 i_t}` for `t ∈ S`). -/
theorem topGL_fibType (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) {S : RS n}
    (h : (zeroRS n).carrier ⊆ S.carrier) :
    FibType (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) n I (retr h : S ⟶ zeroRS n)
      (TopCat.of (ULift.{1} (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.FibX n (Iv I) (Sv S)))) := by
  have key : ∀ (U : Finset (Fin n)), U = ∅ → ∀ b,
      TopWE (TopCat.of (fiber (endpointMap (SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map
        (rigidRetrGL (I := Iv I) (Sv S) U))).hom) b))
        (TopCat.of (ULift.{1} (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.FibX n (Iv I) (Sv S)))) := by
    intro U hU
    subst hU
    exact StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.topWE_fiber_projR n (Iv I) (Sv S)
  have h1 := fibAll_iff_of_square _ _ _ _ (toTop_sq (mayCmp_sq I S (zeroRS n)))
    (weq_real _ (weq_glMayU_rigidGL I S)) (weq_real _ (weq_glMayU_rigidGL I (zeroRS n)))
    (TopCat.of (ULift.{1} (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.FibX n (Iv I) (Sv S))))
  have h2 := fibAll_iff_of_square _ _ _ _ (toTop_sq (mayGU_sq I hc h))
    (weq_real _ (weq_glMayToGU S hc)) (weq_real _ (weq_glMayToGU (zeroRS n) hc))
    (TopCat.of (ULift.{1} (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.FibX n (Iv I) (Sv S))))
  exact h2.1 (h1.2 (key _ sv_zero))

end StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop
