module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.LineAction
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Spectrum
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeConeUnit
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.HomologyActionCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual unit `sUnitSpec : kuGeom ⟶ sku` is a stable weak equivalence

* `wLift B v`: a vertex of the middle object `WB B(𝟏)` lying over a vertex `v` of `B(𝟏)`, given by the
  extra degeneracy `extraDeg'` of the augmented bar `B(D, D, XB B) → XB B` (its section `s'`);
  **`zL_wLift`**: the left leg `zL` carries it to `v`;
* `unitOne_vMay`: the actual level-one unit carries the line vertex `σ(1)` of `KGeom(𝟏)` to the line vertex
  `σ(1, 0)` of `sGamma(𝟏)` (`epsOne_natural`, `epsOne_sigOne`, `sigOne_epsOne`);
* **`sUnitSpec_isStableWeakEquivalence`**: the literal `sUnitSpec = GammaSpace.nablaMap unitΓ : kuGeom ⟶ sku` is a
  stable weak equivalence. The proof is `sUnitSpec_stable_of_act` at `w₀ = wLift KGeom (σ 1)`, with the
  homology hypothesis given by `seqData_act_line`, i.e. the all-degree `sQuillen`.

The argument uses no grouplike hypothesis on `KGeom`. Its inputs are:
* the strict-monoid McDuff–Segal theorem applied through the rectification;
* the translation weakness for `sGamma`;
* the identification of rectified translations with the Γ-fold line actions;
* the fibre-acyclic recognition, with `π₁` bijectivity and the level connectivity.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification RectBar StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-- **A vertex of the middle object over a given vertex**, from the extra degeneracy of the augmented bar. -/
def wLift (B : GammaSpace.{0}) (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) :
    (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌ :=
  ((((Rect.extraDeg' (XB B)).s').hom.app (PiSegal.P 1)).app (op ⦋0⦌)).toFun v

theorem zL_wLift (B : GammaSpace.{0}) (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) :
    (UniverseGeneralGammaRectification.zL B).app _ (wLift B v) = v := by
  have h := congrArg (fun φ => ((φ.hom.app (PiSegal.P 1)).app (op ⦋0⦌)).toFun v) (Rect.extraDeg' (XB B)).s'_comp_ε
  exact h

/-- **The actual level-one unit carries the line vertex to the line vertex.** -/
theorem unitOne_vMay : unitOne.app _ (vMay uContPermCat uLine) = vMay sContPermCat sLine := by
  change (arrowOf (mayMapAt unitF (FinPt.of 1))).singNerveMap.app _
      ((mayContPermCat uContPermCat (Fin 2) 0).toContArrowCat.singBase ((sigOne uContPermCat).obMap uLine) (op ⦋0⦌)) = _
  refine (singNerveMap_singBase (arrowOf (mayMapAt unitF (FinPt.of 1)))
    ((sigOne uContPermCat).obMap uLine) (op ⦋0⦌)).trans ?_
  change ContArrowCat.singBase _ _ _ = ContArrowCat.singBase _ ((sigOne sContPermCat).obMap sLine) (op ⦋0⦌)
  congr 1
  have hinj : Function.Injective (epsOne sContPermCat).obMap := fun a b h => by
    have e := congrArg (fun F => ContArrowFunctor.obMap F) (sigOne_epsOne (P := sContPermCat))
    have ea : (sigOne sContPermCat).obMap ((epsOne sContPermCat).obMap a) = a := congrFun e a
    have eb : (sigOne sContPermCat).obMap ((epsOne sContPermCat).obMap b) = b := congrFun e b
    rw [← ea, ← eb, h]
  apply hinj
  have h1 : (epsOne sContPermCat).obMap ((arrowOf (mayMapAt unitF (FinPt.of 1))).obMap
      ((sigOne uContPermCat).obMap uLine)) =
      (arrowOf unitF).obMap ((epsOne uContPermCat).obMap ((sigOne uContPermCat).obMap uLine)) :=
    congrFun (congrArg (fun F => ContArrowFunctor.obMap F) (epsOne_natural unitF)) _
  have h2 : (epsOne uContPermCat).obMap ((sigOne uContPermCat).obMap uLine) = uLine :=
    congrFun (congrArg (fun F => ContArrowFunctor.obMap F) (epsOne_sigOne (P := uContPermCat))) uLine
  have h3 : (epsOne sContPermCat).obMap ((sigOne sContPermCat).obMap sLine) = sLine :=
    congrFun (congrArg (fun F => ContArrowFunctor.obMap F) (epsOne_sigOne (P := sContPermCat))) sLine
  rw [h1, h2, h3]
  rfl

/-- **The literal actual unit `sUnitSpec = ∇(unitΓ) : kuGeom ⟶ sku` is a stable weak equivalence.** -/
theorem sUnitSpec_isStableWeakEquivalence : Spectrum.IsStableWeakEquivalence sUnitSpec := by
  let w₀ := wLift KGeom (vMay uContPermCat uLine)
  have hK : (UniverseGeneralGammaRectification.zL KGeom).app _ w₀ = vMay uContPermCat uLine := zL_wLift KGeom _
  have hS : (UniverseGeneralGammaRectification.zL sGamma).app _ (w₀' w₀) = vMay sContPermCat sLine := by
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) w₀) (UniverseGeneralGammaRectification.zL_natural unitΓ)
    refine e.trans ?_
    change unitOne.app _ ((UniverseGeneralGammaRectification.zL KGeom).app _ w₀) = _
    rw [hK]
    exact unitOne_vMay
  refine sUnitSpec_stable_of_act w₀ fun q => ?_
  rw [hK, hS]
  exact seqData_act_line q

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
