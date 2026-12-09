module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.StabilizationHom
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stabilization at a component of an Ω-spectrum
-/

open CategoryTheory Limits Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ArithmeticFractureSquare.Serre StableAdams.MappingTorusLoopClass
open StableAdams.SequentialMappingCone.OrderedStableSuspension StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open scoped unitInterval Topology.Homotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace

private def pathFinOneHomeo {Y : Type u} [TopologicalSpace Y] (y : Y) :
    Path y y ≃ₜ Ω^ (Fin 1) Y y :=
  (pathGenLoopHomeo y).trans (GenLoop.congr y (Equiv.ofUnique Unit (Fin 1)))

private theorem firstIterPointMap (E : Spectrum.{u}) :
    iterPointMap E 1 = (toContinuousMap (pathFinOneHomeo (E.rb 1))).comp (E.realAdjoint 0) := by
  ext x : 1
  apply GenLoop.ext
  intro t
  rfl

private theorem secondIterPointMap (E : Spectrum.{u}) :
    suspensionLoops E 1 1 =
      (toContinuousMap (loopShiftHomeo 0 (E.rb 2))).comp
      ((toContinuousMap (pathFinOneHomeo (Path.refl (E.rb 2)))).comp
        ((pathPost (E.realAdjoint 1) (RelativeCategoryHammocks.realAdjoint_base E 1)).comp
          (toContinuousMap (pathFinOneHomeo (E.rb 1)).symm))) := by
  ext a : 1
  apply GenLoop.ext
  intro t
  change _ = loopShiftHomeo 0 (E.rb 2) (pathFinOneHomeo (Path.refl (E.rb 2))
    (pathPost (E.realAdjoint 1) (RelativeCategoryHammocks.realAdjoint_base E 1) ((pathFinOneHomeo (E.rb 1)).symm a))) t
  rw [loopShiftHomeo_apply]
  change E.realStruct 1 (a (Fin.init t), t (Fin.last 1)) =
    E.realStruct 1 (a (fun _ => t ((0 : Fin 1).castSucc)), t (Fin.last 1))
  congr 2
  apply congrArg (fun v : Fin 1 → I => a v)
  funext i
  exact congrArg (Fin.init t) (Subsingleton.elim i (0 : Fin 1))

private theorem iterPointMap_two_weak {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) :
    IsWeakHomotopyEquivalence (iterPointMap E 2) := by
  have h1 : IsWeakHomotopyEquivalence (iterPointMap E 1) := by
    rw [firstIterPointMap]
    exact (IsWeakHomotopyEquivalence.of_homeomorph (pathFinOneHomeo (E.rb 1))).comp (hE 0)
  have hp := RelativeCategoryHammocks.LoopWeak.isWeakHomotopyEquivalence_pathPost (E.realAdjoint 1)
    (RelativeCategoryHammocks.realAdjoint_base E 1) (fun k => (hE 1).2 k (E.rb 1))
  change IsWeakHomotopyEquivalence ((suspensionLoops E 1 1).comp (iterPointMap E 1))
  rw [secondIterPointMap]
  apply IsWeakHomotopyEquivalence.comp _ h1
  exact (IsWeakHomotopyEquivalence.of_homeomorph (loopShiftHomeo 0 (E.rb 2))).comp
    ((IsWeakHomotopyEquivalence.of_homeomorph (pathFinOneHomeo (Path.refl (E.rb 2)))).comp
      (hp.comp (IsWeakHomotopyEquivalence.of_homeomorph (pathFinOneHomeo (E.rb 1)).symm)))

private theorem normalizationHom_bijective {Z : Type u} [TopologicalSpace Z] {z : Z}
    (n : ℕ) [NeZero n] (i : Fin n) (a : Ω^ (Fin n) Z z) :
    Function.Bijective (normalizationHom n i a) :=
  (componentMulEquiv (translateEquiv i (GenLoop.symmAt i a)) a (backtrackPath n i a) 1).bijective

private theorem map_bijective_of_weak {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {G : C(X,Y)} (hG : IsWeakHomotopyEquivalence G) {x : X} {y : Y} (h : G x = y) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) G h) := by
  subst y
  have he : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) G (rfl : G x = G x) =
      homotopyGroupMap (Fin 1) G x := by
    funext a
    induction a using Quotient.inductionOn
    rfl
  rw [he]
  exact hG.2 0 x

private theorem iterClassHom_two_bijective {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum)
    (x : |toSSet.obj (E.E 0)|) : Function.Bijective (iterClassHom E x 2) := by
  have hstep := map_bijective_of_weak (iterPointMap_two_weak hE) (iterPointMap_apply E 2 x)
  exact hstep.comp (HomotopyGroup.pi1MulEquivFundamentalGroup (x := x)).symm.bijective

private theorem stableClass_bijective {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) :
    Function.Bijective (fun a : HomotopyGroup (Fin 3) (|toSSet.obj (E.E 2)|) (E.rb 2) =>
      Multiplicative.ofAdd (stageClass E 1 2 1 (by decide) (Additive.ofMul a))) := by
  have hst : Function.Bijective (stageClass E 1 2 1 (by decide)) := by
    rw [stageClass_at E 1 2 1 1 (by decide) (by decide) (by decide)
      (originalObjEq E 1 2 1 (by decide))]
    exact OmegaSpectrumReplacement.bijective_colimit_ι_of_isOmegaSpectrum hE 1 1
  exact Multiplicative.ofAdd.bijective.comp (hst.comp Additive.ofMul.bijective)

/-- The actual ordered trace identifies π₁ at any realized level-zero point of an Ω-spectrum
with the first stable group, not just at the pointed vertex. -/
theorem traceHom_bijective {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum)
    (x : |toSSet.obj (E.E 0)|) : Function.Bijective (traceHom E x) :=
  (stableClass_bijective hE).comp ((frontShiftMulEquiv (E.rb 2) 2).bijective.comp
    ((normalizationHom_bijective 2 0 (iterPoint E x 2)).comp (iterClassHom_two_bijective hE x)))

/-- The first stable homotopy group of the spectrum computed at the specified component. -/
def traceEquiv {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) (x : |toSSet.obj (E.E 0)|) :
    FundamentalGroup (|toSSet.obj (E.E 0)|) x ≃* Multiplicative (E.stableHomotopyGroup 1) :=
  MulEquiv.ofBijective (traceHom E x) (traceHom_bijective hE x)

@[simp] theorem traceEquiv_apply {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum)
    (x : |toSSet.obj (E.E 0)|) (a : FundamentalGroup (|toSSet.obj (E.E 0)|) x) :
    traceEquiv hE x a = traceHom E x a := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
