module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.StageTransition
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Collapse
public import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.RealizedFiber
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.FiniteMatchingObject
import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import StableAdams.AlgebraicTopology.GammaSpace.PathCone.PointedKanCospanFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped unitInterval Topology Topology.Homotopy Simplicial
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.Whitehead
open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp

noncomputable section
universe u

namespace StableAdams.FiberQuotientStableEquivalence

theorem iter_const {P Q : PtSp.{u}} (f : P.Hom Q) (hf : ∀ x, f.1 x = Q.base) :
    ∀ (k : ℕ) (x : (P.iter k).X), (f.iter k).1 x = (Q.iter k).base := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro x
    obtain ⟨z, rfl⟩ := Susp.mk_surjective (P.iter k).base x
    change sm (Q.iter k).base (show I × (P.iter k).X from z).1
      ((f.iter k).1 (show I × (P.iter k).X from z).2) = Susp.pt (Q.iter k).base
    rw [ih, sm_base]

theorem from_terminal_iter_const {T Q : Spectrum.{u}} (c : T ⟶ Q) (hT : IsTerminal T)
    (n k : ℕ) (x : ((realPtSp T n).iter k).X) :
    ((gHom c n).iter k).1 x = ((realPtSp Q n).iter k).base := by
  apply iter_const (gHom c n) _ k x
  intro z
  let L := Spectrum.level n ⋙ PtSSet.toSSet ⋙ StableAdams.GammaSpaceHomotopyTheory.CGLimits.realCG
  have : PreservesLimit (Functor.empty Spectrum.{u}) L := by dsimp [L]; infer_instance
  have ht : IsTerminal (L.obj T) := hT.isTerminalObj L _
  have hz : z = T.rb n := cg_terminal_elements ht (T.rb n) z
  rw [hz]
  exact (gHom c n).2

theorem projectOfEq_injective {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (q : C(X, Y)) (y : Y) (A : Set X) (hA : A = fiber q y) (a : A)
    (hq : IsSerreFibration q) (d : ℕ) :
    Function.Injective (fun z : RelHomotopyGroup (d + 2) X A a ↦
      projectMulEquivOfEq q y A hA a hq d z) :=
  (projectMulEquivOfEq q y A hA a hq d).injective

variable {P E T Q : Spectrum.{u}} (i : P ⟶ E) (t : P ⟶ T) (f : E ⟶ Q) (c : T ⟶ Q)
  (hT : IsTerminal T) (hw : i ≫ f = t ≫ c)

include hT hw in
theorem stage_collapse_const (n k : ℕ) :
    ∀ x ∈ Set.range ((gHom i n).iter k).1,
      ((gHom f n).iter k).1 x = ((realPtSp Q n).iter k).base := by
  rintro _ ⟨z, rfl⟩
  rw [iter_comm i t c f hw n k z]
  exact from_terminal_iter_const c hT n k _

abbrev RelativeStage (n d k : ℕ) :=
  RelHomotopyGroup (d + 2) ((realPtSp E n).iter k).X
    (Set.range ((gHom i n).iter k).1) (ptR ((gHom i n).iter k))

def stageCollapse (n d k : ℕ) : RelativeStage i n d k → triObj Q n d k :=
  fun z ↦ Additive.ofMul (collapse _ (ptR ((gHom i n).iter k))
    ((realPtSp Q n).iter k).base ((gHom f n).iter k).1
    (stage_collapse_const i t f c hT hw n k) z)

theorem stageCollapse_one (n d k : ℕ) :
    stageCollapse i t f c hT hw n d k 1 = 0 := by
  have h := (collapseHom _ (ptR ((gHom i n).iter k)) ((realPtSp Q n).iter k).base
      ((gHom f n).iter k).1 (stage_collapse_const i t f c hT hw n k) d).map_one
  rw [StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.one_def] at h
  unfold stageCollapse
  rw [StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.one_def]
  exact congrArg Additive.ofMul h

theorem stageCollapse_sigma (n d k : ℕ) (z : RelativeStage i n d (k + 1)) :
    stageCollapse i t f c hT hw (n + 1) d k
        (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.mapHom d (σPair i n k) z) =
      sigmaStep Q n d k (stageCollapse i t f c hT hw n d (k + 1) z) := by
  exact congrArg Additive.ofMul
    (collapse_pair_natural _ _ _ _ (stage_collapse_const i t f c hT hw n (k + 1))
      _ _ (stage_collapse_const i t f c hT hw (n + 1) k)
      (σPair i n k) (sigmaIter Q n k).1 (sigmaIter Q n k).2
      (ContinuousMap.ext (sigmaIter_natural f n k)) z)

theorem stageCollapse_base_injective
    (hp : Spectrum.IsLevelFibration f) (h : IsPullback i t f c) (n d : ℕ) :
    Function.Injective (stageCollapse i t f c hT hw n d 0) := by
  let L := Spectrum.level n ⋙ PtSSet.toSSet
  have : PreservesLimit (cospan f c) L := by dsimp [L]; infer_instance
  have : PreservesLimit (Functor.empty Spectrum.{u}) L := by dsimp [L]; infer_instance
  have hL := h.map L
  have ht := hT.isTerminalObj L _
  have : Fibration (L.map f) := (SSet.modelCategoryQuillen.fibration_iff _).mpr (hp n)
  have hA : Set.range ((gHom i n).iter 0).1 =
      fiber (realMap f n).f (Q.rb n) := by
    have hr := realized_pullback_range (L.map i) (L.map t) (L.map f) (L.map c) hL ht (T.rb n)
    change Set.range (realMap i n).f =
      fiber (realMap f n).f ((realMap c n).f (T.rb n)) at hr
    have hb : (realMap c n).f (T.rb n) = Q.rb n := (realMap c n).map_pt
    change Set.range (realMap i n).f = fiber (realMap f n).f (Q.rb n)
    exact hr.trans (congrArg (fiber (realMap f n).f) hb)
  have he : ∀ z : RelativeStage i n d 0,
      stageCollapse i t f c hT hw n d 0 z =
        Additive.ofMul (projectMulEquivOfEq (realMap f n).f (Q.rb n) _ hA
          (ptR ((gHom i n).iter 0))
          (StableAdams.GammaSpaceHomotopyTheory.FiniteMatchingRealization.realization_serre (L.map f)) d z) := by
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      exact (congrArg Additive.ofMul
        (projectMulEquivOfEq_mk (realMap f n).f (Q.rb n) _ hA
          (ptR ((gHom i n).iter 0))
          (StableAdams.GammaSpaceHomotopyTheory.FiniteMatchingRealization.realization_serre (L.map f)) d z)).symm
  intro z z' hz
  rw [he, he] at hz
  exact projectOfEq_injective (realMap f n).f (Q.rb n) _ hA
    (ptR ((gHom i n).iter 0))
    (StableAdams.GammaSpaceHomotopyTheory.FiniteMatchingRealization.realization_serre (L.map f)) d
    (congrArg Additive.toMul hz)

end StableAdams.FiberQuotientStableEquivalence
