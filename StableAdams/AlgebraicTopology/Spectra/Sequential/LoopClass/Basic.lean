module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.FrontCoordinate
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Normalization
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClass
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.SequentialMappingCone.OrderedStableSuspension

def iterPoint (E : Spectrum.{u}) (x : |toSSet.obj (E.E 0)|) (n : ℕ) :
    Ω^ (Fin n) (|toSSet.obj (E.E n)|) (E.rb n) := match n with
  | 0 => (genLoopHomeoOfIsEmpty (Fin 0) (E.rb 0)).symm x
  | n+1 => E.suspLoop n n (iterPoint E x n)

def iterLoop (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|} (p : Path x x) (n : ℕ) :
    Path (iterPoint E x n) (iterPoint E x n) := match n with
  | 0 => p.map (genLoopHomeoOfIsEmpty (Fin 0) (E.rb 0)).symm.continuous
  | n+1 => (iterLoop E p n).map (suspensionLoops E n n).continuous

def iterLoopClass (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|} (p : Path x x) (n : ℕ) :
    HomotopyGroup (Fin 1) (Ω^ (Fin n) (|toSSet.obj (E.E n)|) (E.rb n)) (iterPoint E x n) :=
  ⟦(genLoopEquivOfUnique (Fin 1)).symm (iterLoop E p n)⟧

theorem iterLoopClass_succ (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|}
    (p : Path x x) (n : ℕ) :
    iterLoopClass E p (n+1) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (suspensionLoops E n n) rfl (iterLoopClass E p n) := by
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro t
  rfl

def translatedStage (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|}
    (p : Path x x) (r : ℕ) :
    HomotopyGroup (Fin (r+2)) (|toSSet.obj (E.E (r+1))|) (E.rb (r+1)) :=
  frontShift (E.rb (r+1)) (r+1)
    (normalizedClass (r+1) 0 (iterPoint E x (r+1)) (iterLoopClass E p (r+1)))

def stableStage (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|} (p : Path x x) (k : ℕ) :
    E.stableHomotopyGroup 1 :=
  stageClass E 1 (k+2) (k+1) (by omega) (Additive.ofMul (translatedStage E p (k+1)))

def stableTrace (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|} (p : Path x x) :
    E.stableHomotopyGroup 1 := stableStage E p 0

def iterBasepointPath (E : Spectrum.{u}) {x y : |toSSet.obj (E.E 0)|} (path : Path x y)
    (level : ℕ) : Path (iterPoint E x level) (iterPoint E y level) := match level with
  | 0 => path.map (genLoopHomeoOfIsEmpty (Fin 0) (E.rb 0)).symm.continuous
  | level + 1 => (iterBasepointPath E path level).map (suspensionLoops E level level).continuous

theorem iterLoopClass_basepointChange (E : Spectrum.{u}) {x y : |toSSet.obj (E.E 0)|}
    (path : Path x y) (source : Path x x) (target : Path y y)
    (transported : basepointChange path 1 ⟦(genLoopEquivOfUnique (Fin 1)).symm source⟧ =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm target⟧) (level : ℕ) :
    basepointChange (iterBasepointPath E path level) 1 (iterLoopClass E source level) =
      iterLoopClass E target level := by
  induction level with
  | zero =>
    let view : C(|toSSet.obj (E.E 0)|, Ω^ (Fin 0) (|toSSet.obj (E.E 0)|) (E.rb 0)) :=
      (genLoopHomeoOfIsEmpty (Fin 0) (E.rb 0)).symm
    have represented (point : |toSSet.obj (E.E 0)|) (loop : Path point point) :
        iterLoopClass E loop 0 =
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map view rfl ⟦(genLoopEquivOfUnique (Fin 1)).symm loop⟧ := by
      apply congrArg Quotient.mk''
      apply GenLoop.ext
      intro _
      rfl
    rw [represented x source, represented y target]
    exact (basepointChange_map view path 1 _).trans
      (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map view rfl) transported)
  | succ level induction =>
    rw [iterLoopClass_succ, iterLoopClass_succ]
    exact (basepointChange_map (suspensionLoops E level level) (iterBasepointPath E path level)
      1 (iterLoopClass E source level)).trans
      (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (suspensionLoops E level level) rfl) induction)

theorem stableTrace_basepointChange (E : Spectrum.{u}) {x y : |toSSet.obj (E.E 0)|}
    (path : Path x y) (source : Path x x) (target : Path y y)
    (transported : basepointChange path 1 ⟦(genLoopEquivOfUnique (Fin 1)).symm source⟧ =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm target⟧) :
    stableTrace E target = stableTrace E source := by
  have atLevel := iterLoopClass_basepointChange E path source target transported 2
  have normalized := normalizedClass_basepointChange 2 0 (iterBasepointPath E path 2)
    (iterLoopClass E source 2)
  rw [atLevel] at normalized
  unfold stableTrace stableStage translatedStage
  exact congrArg (fun arg ↦ stageClass E 1 2 1 (by omega)
    (Additive.ofMul (frontShift (E.rb 2) 2 arg))) normalized

private def pathPrefix {X : Type u} [TopologicalSpace X] {x y : X} (path : Path x y) (time : I) :
    Path x (path time) where
  toFun point := path ⟨(point : ℝ) * time, unitInterval.mul_mem point.2 time.2⟩
  continuous_toFun := path.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
  source' := (path_apply_congr path (by simp)).trans path.source
  target' := path_apply_congr path (one_mul _)

theorem basepointChange_one_conjugate {X : Type u} [TopologicalSpace X] {x y : X}
    (path : Path x y) (loop : Path x x) :
    basepointChange path 1 ⟦(genLoopEquivOfUnique (Fin 1)).symm loop⟧ =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm (path.symm.trans (loop.trans path))⟧ := by
  let family (time : I) : Path (path time) (path time) :=
    (pathPrefix path time).symm.trans (loop.trans (pathPrefix path time))
  have prefixContinuous : Continuous fun point : I × I ↦ pathPrefix path point.1 point.2 :=
    path.continuous.comp (((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
  have familyContinuous : Continuous fun point : I × I ↦ family point.1 point.2 :=
    Path.trans_continuous_family (fun time ↦ (pathPrefix path time).symm)
      (Path.symm_continuous_family _ prefixContinuous)
      (fun time ↦ loop.trans (pathPrefix path time))
      (Path.trans_continuous_family (fun _ : I ↦ loop) (loop.continuous.comp continuous_snd)
        _ prefixContinuous)
  let square : C(Cube 1 × I, X) :=
    (⟨↿family, familyContinuous⟩ : C(I × I, X)).comp
      ⟨fun point ↦ (point.2, point.1 0),
        continuous_snd.prodMk ((continuous_apply (0 : Fin 1)).comp continuous_fst)⟩
  let padded := (Path.refl x).symm.trans (loop.trans (Path.refl x))
  have prefixZero (point : I) : pathPrefix path 0 point = x :=
    (path_apply_congr path (by simp)).trans path.source
  have prefixOne (point : I) : pathPrefix path 1 point = path point :=
    path_apply_congr path (mul_one _)
  have start (point : Cube 1) :
      square (point, 0) = ((genLoopEquivOfUnique (Fin 1)).symm padded) point := by
    change family 0 (point 0) = padded (point default)
    rw [Subsingleton.elim (default : Fin 1) 0]
    exact path_trans_apply_congr _ _ _ _ (fun _ ↦ prefixZero _)
      (fun _ ↦ path_trans_apply_congr _ _ _ _ (fun _ ↦ rfl) prefixZero _) _
  have sides (point : Cube 1) (bound : point ∈ cubeBoundary 1) (time : I) :
      square (point, time) = path time := by
    obtain ⟨index, endpoint⟩ := bound
    rw [Subsingleton.elim index 0] at endpoint
    change family time (point 0) = path time
    rcases endpoint with endpoint | endpoint
    · rw [endpoint]; exact (family time).source
    · rw [endpoint]; exact (family time).target
  have finish (point : Cube 1) :
      square (point, 1) = ((genLoopEquivOfUnique (Fin 1)).symm
        (path.symm.trans (loop.trans path))) point := by
    change family 1 (point 0) = (path.symm.trans (loop.trans path)) (point default)
    rw [Subsingleton.elim (default : Fin 1) 0]
    exact path_trans_apply_congr (pathPrefix path 1).symm (loop.trans (pathPrefix path 1))
      path.symm (loop.trans path) (fun _ ↦ prefixOne _)
      (fun time ↦ path_trans_apply_congr loop (pathPrefix path 1) loop path
        (fun _ ↦ rfl) prefixOne time) _
  have paddedHomotopic : padded.Homotopic loop :=
    (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_refl _)).trans
      (Path.Homotopic.refl_trans _)
  have paddedClass : (⟦(genLoopEquivOfUnique (Fin 1)).symm padded⟧ : HomotopyGroup (Fin 1) X x) =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm loop⟧ := by
    apply Quotient.sound
    apply genLoop_homotopic_of_path
    simpa only [Equiv.apply_symm_apply] using paddedHomotopic
  rw [← paddedClass, basepointChange_mk path _ ⟨start, sides⟩]
  exact congrArg Quotient.mk'' (GenLoop.ext _ _ finish)

theorem stableTrace_conjugate (E : Spectrum.{u}) {x y : |toSSet.obj (E.E 0)|}
    (path : Path x y) (loop : Path x x) :
    stableTrace E (path.symm.trans (loop.trans path)) = stableTrace E loop :=
  stableTrace_basepointChange E path loop _ (basepointChange_one_conjugate path loop)

end StableAdams.MappingTorusLoopClass
