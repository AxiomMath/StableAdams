module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.DiskLegEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.HausdorffPermutativeStructure
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLLevelHomotopyEquiv
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.ResolutionComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.CollapsedFace
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.ExtremeDecompositions
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.AugmentationEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.SingletonPushFamily
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.SingletonPushWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLPoints
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Both legs out of the face-fusion object are equivalences

* `aHEY`, **`isEquiv_aRigY`**: the leg `a` (`aHE`, criterion `isWeak_singPush_of_he`);
* `bT_ιT`: on single blocks the leg `b` is `h_D` (cp `dXr_tensN_eq_cubeF`);
* `dHE` (`h_D = coneSph ∘ xrMC`, `coneSphHE`), `heOfHomotopic`, **`bHE`**: `b ≃ h_D ∘ a` through the
  scaling homotopy, so `b` is a homotopy equivalence;
* `bHEY`, `gHomeoY`, **`isEquiv_bRigY`**.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.Graded CategoryTheory unitInterval GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates StableAdams.PolarDeformationRetraction

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

/-! ### The leg `a` -/

/-- The leg `a` is a homotopy equivalence in every grade. -/
def aHEY : ∀ k, ContinuousMap.HomotopyEquiv (XY k) (dDGL.X k)
  | 0 =>
    haveI : Subsingleton (dDGL.X 0) := dDGL.subsingleton_X_zero
    (homeoOfSubsingleton (ptY 0) (dDGL.pt 0)).toHomotopyEquiv
  | M + 1 => aHE M

theorem aHEY_apply : ∀ k (x : XY k), aHEY k x = fXY k x
  | 0, _ => dDGL.subsingleton_X_zero.elim _ _
  | _ + 1, _ => rfl

/-- **The leg `a` is an equivalence of Γ-spaces with rigid sections.** -/
theorem isEquiv_aRigY : RigSObj.IsEquiv aRigY := fun n J S => by
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
    (GammaSpaceRigidSections.pushRigidK (hptP := yPointed)
      (hptQ := StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels) aFCY (toNG J) S).singNerveMap
  rw [pushRigidK_eq]
  exact isWeak_pushRigidK_of_singPushS _ S (isWeak_singPushS_of_full _ S
    (isWeak_singPush_of_he _ (fun k => aHEY k) aHEY_apply (fun k => Homeomorph.refl _) (fun _ _ => rfl)))

/-! ### The leg `b` -/

theorem bT_ιT {M : ℕ} (X : dglBlock.Xr (M + 1)) : bT (ιT X) = dXr M X := by
  have h := dXr_tensN_eq_cubeF (n := 0) (fun _ => M) (fun _ => X)
  refine Eq.trans ?_ h.symm
  show compactAct (trInvN 1) ((reVec (epsP (sc0 M))).onePointCongr
    ((flatH (fun _ : Fin 1 => M + 1)).onePointCongr (cubeF (fun _ : Fin 1 => M + 1)
      ((fun _ => xrMC M X), fun _ _ => 0)))) = _
  rw [trInvN_one, StableAdams.ConnectiveComplexKTheory.compactAct_one]
  induction cubeF (fun _ : Fin 1 => M + 1) ((fun _ => xrMC M X), fun _ _ => 0) using OnePoint.rec with
  | infty => rfl
  | coe w => rfl

/-- `h_D` as a homotopy equivalence. -/
def dHE (M : ℕ) : ContinuousMap.HomotopyEquiv (dglBlock.Xr (M + 1)) (OnePoint (Fin (M + 1) → ℂ)) :=
  (xrMC M).toHomotopyEquiv.trans (coneSphHE (n := M + 1))

theorem dHE_apply {M : ℕ} (X : dglBlock.Xr (M + 1)) : dHE M X = dXr M X := (dXr_eq_coneSph_xrMC M X).symm

/-- A map homotopic to a homotopy equivalence is a homotopy equivalence. -/
def heOfHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (f : C(X, Y)) (h : f.Homotopic e.toFun) : ContinuousMap.HomotopyEquiv X Y where
  toFun := f
  invFun := e.invFun
  left_inv := (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl e.invFun) h).trans e.left_inv
  right_inv := (ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv

theorem bT_homotopic (M : ℕ) :
    (⟨bT, continuous_bT⟩ : C(ZT M, OnePoint (Fin (M + 1) → ℂ))).Homotopic ((aHE M).trans (dHE M)).toFun := by
  refine ⟨⟨⟨fun p => bT (scT p.2 p.1), ?_⟩, fun w => ?_, fun w => ?_⟩⟩
  · exact continuous_bT.comp (continuous_scT.comp (continuous_snd.prodMk continuous_fst))
  · show bT (scT w 0) = bT w
    rw [scT_zero]
  · show bT (scT w 1) = dHE M (aT w)
    rw [scT_one, bT_ιT, dHE_apply]

/-- **The leg `b` is a homotopy equivalence in positive grade.** -/
def bHE (M : ℕ) : ContinuousMap.HomotopyEquiv (ZT M) (OnePoint (Fin (M + 1) → ℂ)) :=
  heOfHomotopic ((aHE M).trans (dHE M)) ⟨bT, continuous_bT⟩ (bT_homotopic M)

/-- The leg `b` is a homotopy equivalence in every grade. -/
def bHEY : ∀ k, ContinuousMap.HomotopyEquiv (XY k) (SphX k)
  | 0 => (homeoOfSubsingleton (ptY 0) (ptX 0)).toHomotopyEquiv
  | M + 1 => (bHE M).trans (sphXHomeo (Nat.succ_pos M)).symm.toHomotopyEquiv

theorem bHEY_apply : ∀ k (x : XY k), bHEY k x = bXY k x
  | 0, _ => Subsingleton.elim _ _
  | _ + 1, _ => rfl

/-- The labels of the leg `b` as homeomorphisms. -/
def gHomeoY : ∀ k, dDGL.G k ≃ₜ MatrixUnits k
  | 0 =>
    haveI : Subsingleton (dDGL.G 0) := dDGL.subsingleton_G_zero
    homeoOfSubsingleton 1 1
  | M + 1 =>
    { toEquiv := ((glPtMulEquiv (M + 1)).trans (glTI (M + 1))).toEquiv
      continuous_toFun := (continuous_glTI (M + 1)).comp (SphereZigzagCoordinates.continuous_glPtMulEquiv (M + 1))
      continuous_invFun := (SphereZigzagCoordinates.continuous_glPtMulEquiv_symm (M + 1)).comp
        ((continuous_glTI (M + 1)).congr fun _ => rfl) }

theorem gHomeoY_apply : ∀ k (g : dDGL.G k), gHomeoY k g = bGZ k g
  | 0, _ => Subsingleton.elim _ _
  | _ + 1, _ => rfl

/-- **The leg `b` is an equivalence of Γ-spaces with rigid sections.** -/
theorem isEquiv_bRigY : RigSObj.IsEquiv bRigY := fun n J S => by
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
    (GammaSpaceRigidSections.pushRigidK (hptP := yPointed) (hptQ := pointedLabels_GL) bFCY (toNG J) S).singNerveMap
  rw [pushRigidK_eq]
  exact isWeak_pushRigidK_of_singPushS _ S (isWeak_singPushS_of_full _ S
    (isWeak_singPush_of_he _ (fun k => bHEY k) bHEY_apply (fun k => gHomeoY k) gHomeoY_apply))

end StableAdams.ArithmeticFractureSquare.Coherent
