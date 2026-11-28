module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.Augmentation
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.DerivedRank
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.UniversalCylinder
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ordered trace of κ on the literal loop

κ is `|Q̃₀| ∘ κ̃` into level zero of the chosen derived coequalizer. On `loop y cy`, its ordered
trace is the roof transport of the archived `compare` trace, hence the original derived generator.
Orientation: Mathlib's `Path.Homotopy.reparam p f` runs from `p` to its reparametrization; it is
reversed here, so the source clock of `loop` and of `compare` is kept fixed.
Source only; not elaborated. Provenance: fracture-adams κ r956.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial Topology
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open scoped unitInterval
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

section Torus

open ClosedMappingTorus

variable {X : Type*} [TopologicalSpace X] (a : C(X, X))

/-- Reparametrizing the closed loop by the first-half clock does not change its class. -/
theorem loop_reparam_homotopic (x : X) (c : Path (a x) x) :
    ((loop a x c).map (reparam a).continuous).Homotopic (loop a x c) := by
  have hp : (loop a x c).map (reparam a).continuous =
      ((intervalPath a x).reparam double double.continuous double_zero
        (double_of_half_le (t := 1) (by norm_num))).trans (c.map (vertex a).continuous) := by
    ext t
    let leg := intervalPath a x
    let closing := c.map (vertex a).continuous
    let timed := leg.reparam double double.continuous double_zero
      (double_of_half_le (t := 1) (by norm_num))
    change reparam a ((leg.trans closing) t) = (timed.trans closing) t
    rw [Path.trans_apply leg closing t, Path.trans_apply timed closing t]
    split_ifs with h
    · change reparam a (cylinder a (_, x)) = cylinder a (double _, x)
      rfl
    · change reparam a (vertex a (c _)) = vertex a (c _)
      rfl
  rw [hp]
  exact Path.Homotopic.hcomp
    ⟨(Path.Homotopy.reparam (intervalPath a x) double double.continuous double_zero
      (double_of_half_le (t := 1) (by norm_num))).symm⟩
    (Path.Homotopic.refl _)

end Torus

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SegalSphereSpectrum
open RankOneFractureZero DerivedKappa ClosedMappingTorus SegalInterval

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "ψ" => GammaSpace.nablaMap f₀
local notation "Xp" => parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1}) (𝟙 R₀) ψ
local notation "Rt" => StableAdams.SequentialDerivedCoequalizer.replacementFunctor.obj Xp
local notation "At" => StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app Xp
local notation "Qt" => StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app Xp
local notation "Ct" => StableAdams.FreeSequentialSpectra.parallelCylinder ((Rt).map left) ((Rt).map right)
local notation "C₀" => StableAdams.FreeSequentialSpectra.parallelCylinder (𝟙 R₀) ψ
local notation "D₀" => StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj Xp
local notation "cmp" => endomorphismComparison f₀
local notation "d" => endomorphismDerivedStableEquiv f₀ 1
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "κt" => kappaTilde p E eP eS eE e₁ e₃

/-- The derived comparison κ into level zero of the chosen derived coequalizer. -/
def kappa := (Spectrum.realMap Qt 0).f.comp κt

local notation "κ" => kappa p E eP eS eE e₁ e₃

variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃) ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)

local notation "Λy" => RankOneFractureMappingTorus.loop p E eP eS eE e₁ e₃ y cy
local notation "L" => segalRankOneEdgeClosing p E eP eS eE e₁ e₃
  (gammaBase (𝟙 B₀) f₀) (gammaEndomorphismEdge f₀) y cy

theorem loop_reparam_homotopic' :
    ((Λy).map (reparam a₀).continuous).Homotopic (Λy) := by
  unfold RankOneFractureMappingTorus.loop
  exact loop_reparam_homotopic _ _ _

/-- The augmentation image of the κ̃ trace is the archived `compare` trace on the fixed clock. -/
theorem kappaTilde_trace_augmented :
    stableHomotopyGroupMap At 1 (stableTrace Ct ((Λy).map (κt).continuous)) =
      stableTrace C₀ ((Λy).map (compare p E eP eS eE e₁ e₃).continuous) := by
  refine (stableTrace_map At ((Λy).map (κt).continuous)).trans ?_
  refine (stableTrace_ext _ (((Λy).map (κt).continuous).map (Spectrum.realMap At 0).f.continuous)
    (((Λy).map (reparam a₀).continuous).map (compare p E eP eS eE e₁ e₃).continuous) fun t =>
      congrArg (fun m : C(_, _) => m ((Λy) t)) (kappaTilde_augmented p E eP eS eE e₁ e₃)).trans ?_
  exact StableTracePathHomotopy.stableTrace_homotopic C₀
    ((loop_reparam_homotopic' p E eP eS eE e₁ e₃ y cy).map (compare p E eP eS eE e₁ e₃))

/-- The actual stable roof carries the κ̃ trace to the κ trace. -/
theorem kappa_trace_roof :
    stableTrace D₀ ((Λy).map (κ).continuous) =
      d (stableHomotopyGroupMap cmp 1 (stableHomotopyGroupMap At 1 (stableTrace Ct ((Λy).map (κt).continuous)))) := by
  let z := stableTrace Ct ((Λy).map (κt).continuous)
  have hr := ConcreteCategory.congr_hom (endomorphismDerivedStableIso_roof f₀ 1) z
  change d (stableHomotopyGroupMap cmp 1 (stableHomotopyGroupMap At 1 z)) = stableHomotopyGroupMap Qt 1 z at hr
  have hq : stableTrace D₀ ((Λy).map (κ).continuous) =
      stableHomotopyGroupMap Qt 1 (stableTrace Ct ((Λy).map (κt).continuous)) :=
    (stableTrace_ext D₀ ((Λy).map (κ).continuous)
      (((Λy).map (κt).continuous).map (Spectrum.realMap Qt 0).f.continuous) fun _ => rfl).trans
      (stableTrace_map Qt ((Λy).map (κt).continuous)).symm
  exact hq.trans hr.symm

theorem kappa_stableTrace_loop :
    stableTrace D₀ ((Λy).map (κ).continuous) =
      d (stableHomotopyGroupMap cmp 1 (stableTrace C₀ ((Λy).map (compare p E eP eS eE e₁ e₃).continuous))) := by
  rw [kappa_trace_roof, kappaTilde_trace_augmented]

/-- The trace of κ on the literal loop is the original derived generator. -/
theorem kappa_stableTrace_loop_eq_generator :
    stableTrace D₀ ((Λy).map (κ).continuous) = segalDerivedClosingGenerator p E eP eS e₁ eE e₃ y cy := by
  rw [kappa_stableTrace_loop, stableTrace_eq_replacementTrace,
    segalRankOneUniversalReplacementTrace p E eP eS eE e₁ e₃ y cy]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
