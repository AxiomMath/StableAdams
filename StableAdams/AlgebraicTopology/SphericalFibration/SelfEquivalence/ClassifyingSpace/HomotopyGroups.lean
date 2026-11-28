module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LoopMap
public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.LoopMapUnit
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.LocalizedTwoSphere.PositiveBar
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev M := SM X k
private abbrev μ : KContinuous₂ (fun x y : M X k => x*y) := kcont_mul_seq
private abbrev mark := positiveBasepoint (M X k) (μ X k)
private abbrev unitVertex := vertex (singularUnitVertex (M X k))
private abbrev S := TopCat.toSSet.obj (TopCat.of (M X k))
private abbrev eps := (sSetTopAdj.counit.app (TopCat.of (M X k))).hom

private theorem eps_unit : eps X k (unitVertex X k) = (1 : M X k) :=
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.counit_vertex' (TopCat.of (M X k)) (1 : M X k)

private def weakGroups {A B : Type 1} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (hf : IsWeakHomotopyEquivalence f) {x : A} {y : B} (h : f x = y) (n : ℕ) :
    HomotopyGroup (Fin (n+1)) A x ≃* HomotopyGroup (Fin (n+1)) B y :=
  MulEquiv.ofBijective (basedHomotopyGroupHom (N := Fin (n+1)) f h)
    (bijective_basedHomotopyGroupMap f h (hf.2 n x))

def selfEqRankMonoidBarHomotopyGroupMulEquiv (n : ℕ) :
    HomotopyGroup (Fin (n+1)) (M X k) (1 : M X k) ≃*
      HomotopyGroup (Fin (n+2)) |(singularBar (M X k) (μ X k))| (mark X k) :=
  (weakGroups (eps X k) (isWeakHomotopyEquivalence_counit _) (eps_unit X k) n).symm.trans
    ((weakGroups (selfEqRankMonoidRealLoop X k) (selfEqRankMonoidRealLoop_weak X k)
      (singularPositiveLoop_unit (M X k) (μ X k)) n).trans (loopShiftMulEquiv n (mark X k)))

private abbrev barStep : C(|(singularBar (M X k) (μ X k))|, |(singularBar (M X (k+1)) (μ X (k+1)))|) := StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (selfEqRankMonoidBarTensor X k).singNerveMap
private abbrev singStep := StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (selfEqRankMonoidSingStep X k)
private abbrev monStep := (selfEqTensorOneHom X k).toContinuousMap
theorem selfEqRankMonoidBarStep_mark : barStep X k (mark X k) = mark X (k+1) := by
  have h := selfEqRankMonoidRealLoop_stabilize X k (unitVertex X k) 0
  simp only [Path.source] at h
  exact h

private theorem singStep_unit : singStep X k (unitVertex X k) = unitVertex X (k+1) := by
  refine (vertex_naturality (selfEqRankMonoidSingStep X k) _).symm.trans ?_
  apply congrArg vertex
  apply (TopCat.toSSetObjEquiv (TopCat.of (M X (k+1))) _).injective
  exact ContinuousMap.ext fun _ => map_one (selfEqTensorOneHom X k)

private theorem groupSquare {A B C D : Type 1} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {x : A} {y : B} {z : C} {w : D}
    {N : Type} (f : C(A,B)) (g : C(B,D)) (j : C(A,C)) (h : C(C,D))
    (hf : f x = y) (hg : g y = w) (hj : j x = z) (hh : h z = w)
    (e : ∀ t, g (f t) = h (j t)) (c : HomotopyGroup N A x) :
    basedHomotopyGroupMap g hg (basedHomotopyGroupMap f hf c) =
      basedHomotopyGroupMap h hh (basedHomotopyGroupMap j hj c) := by
  induction c using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => e (p.1 t)))

private theorem eps_square (n : ℕ) (c : HomotopyGroup (Fin (n+1)) |S X k| (unitVertex X k)) :
    basedHomotopyGroupMap (eps X (k+1)) (eps_unit X (k+1))
      (basedHomotopyGroupMap (singStep X k) (singStep_unit X k) c) =
    basedHomotopyGroupMap (monStep X k) (map_one (selfEqTensorOneHom X k))
      (basedHomotopyGroupMap (eps X k) (eps_unit X k) c) :=
  groupSquare _ _ _ _ _ _ _ _ (fun x =>
    ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality (TopCat.ofHom (monStep X k))) x) c

private theorem loop_square (n : ℕ) (c : HomotopyGroup (Fin (n+1)) |S X k| (unitVertex X k)) :
    basedHomotopyGroupMap (selfEqRankMonoidRealLoop X (k+1)) (singularPositiveLoop_unit _ _)
      (basedHomotopyGroupMap (singStep X k) (singStep_unit X k) c) =
    basedHomotopyGroupMap (pathPost (barStep X k) (selfEqRankMonoidBarStep_mark X k))
      (pathPost_refl _ _) (basedHomotopyGroupMap (selfEqRankMonoidRealLoop X k) (singularPositiveLoop_unit _ _) c) :=
  groupSquare _ _ _ _ _ _ _ _ (fun x => Path.ext (funext fun t => (selfEqRankMonoidRealLoop_stabilize X k x t).symm)) c

theorem selfEqRankMonoidBarHomotopyGroupMulEquiv_natural (n : ℕ) (v : HomotopyGroup (Fin (n+1)) (M X k) 1) :
    selfEqRankMonoidBarHomotopyGroupMulEquiv X (k+1) n
      (basedHomotopyGroupMap (monStep X k) (map_one (selfEqTensorOneHom X k)) v) =
    basedHomotopyGroupMap (barStep X k) (selfEqRankMonoidBarStep_mark X k)
      (selfEqRankMonoidBarHomotopyGroupMulEquiv X k n v) := by
  let E := fun i => weakGroups (eps X i) (isWeakHomotopyEquivalence_counit _) (eps_unit X i) n
  obtain ⟨c, rfl⟩ := (E k).surjective v
  have h : (E (k+1)).symm (basedHomotopyGroupMap (monStep X k) (map_one (selfEqTensorOneHom X k)) (E k c)) =
      basedHomotopyGroupMap (singStep X k) (singStep_unit X k) c :=
    (E (k+1)).symm_apply_eq.mpr (eps_square X k n c).symm
  change loopShiftMulEquiv n _ (basedHomotopyGroupMap _ _ ((E (k+1)).symm _)) =
    basedHomotopyGroupMap _ _ (loopShiftMulEquiv n _ (basedHomotopyGroupMap _ _ ((E k).symm (E k c))))
  rw [h, MulEquiv.symm_apply_apply, loop_square]
  exact loopShiftMulEquiv_natural n (barStep X k) (selfEqRankMonoidBarStep_mark X k) _

open RelativeCategoryHammocks.LoopWeak

private def componentCounit : ZerothHomotopy |S X k| ≃ ZerothHomotopy (M X k) :=
  Equiv.ofBijective (zerothMap (eps X k)) (isWeakHomotopyEquivalence_counit _).1

private def componentLoop : ZerothHomotopy |S X k| ≃ ZerothHomotopy (Path (mark X k) (mark X k)) :=
  Equiv.ofBijective (zerothMap (selfEqRankMonoidRealLoop X k)) (selfEqRankMonoidRealLoop_weak X k).1

def selfEqRankMonoidBarPiOneEquiv : ZerothHomotopy (M X k) ≃
    HomotopyGroup (Fin 1) |(singularBar (M X k) (μ X k))| (mark X k) :=
  (componentCounit X k).symm.trans ((componentLoop X k).trans
    ((pathComponentsEquiv (mark X k)).trans (unitFinEquiv (mark X k))))

theorem selfEqRankMonoidBarPiOneEquiv_natural (v : ZerothHomotopy (M X k)) :
    selfEqRankMonoidBarPiOneEquiv X (k+1) (zerothMap (monStep X k) v) =
      basedHomotopyGroupMap (barStep X k) (selfEqRankMonoidBarStep_mark X k) (selfEqRankMonoidBarPiOneEquiv X k v) := by
  obtain ⟨c,rfl⟩ := (componentCounit X k).surjective v
  have hc : (componentCounit X (k+1)).symm (zerothMap (monStep X k) (componentCounit X k c)) =
      zerothMap (singStep X k) c := by
    apply (componentCounit X (k+1)).symm_apply_eq.mpr
    induction c using Quotient.inductionOn with
    | h x => exact congrArg ZerothHomotopy.mk (ConcreteCategory.congr_hom
        (sSetTopAdj.counit.naturality (TopCat.ofHom (monStep X k))) x).symm
  have hl : componentLoop X (k+1) (zerothMap (singStep X k) c) =
      zerothMap (pathPost (barStep X k) (selfEqRankMonoidBarStep_mark X k)) (componentLoop X k c) := by
    induction c using Quotient.inductionOn with
    | h x => exact congrArg ZerothHomotopy.mk (Path.ext (funext fun t => (selfEqRankMonoidRealLoop_stabilize X k x t).symm))
  simp only [selfEqRankMonoidBarPiOneEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, hc, hl]
  rw [pathComponentsEquiv_natural, unitFinEquiv_natural]
  rfl

end StableAdams.EvenPicardSpectrum
