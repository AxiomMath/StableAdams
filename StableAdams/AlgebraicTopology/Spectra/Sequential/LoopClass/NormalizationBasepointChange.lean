module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Normalization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalization along a path in the actual loop space

Translation to the constant component removes dependence on the path used to
change the displayed basepoint, without altering the ordered sphere coordinates.
-/

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.MappingTorusLoopClass
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.StableTraceBasepointNormalization

variable {Z : Type u} [TopologicalSpace Z] {z : Z}

/-- Inverse translation varies jointly continuously along an actual loop-space path. -/
def inverseTranslationPathHomotopy (n : ℕ) (i : Fin n)
    {a b : Ω^ (Fin n) Z z} (w : Path a b) :
    (inverseTranslate n i a).Homotopy (inverseTranslate n i b) where
  toFun t := inverseTranslate n i (w t.1) t.2
  continuous_toFun := by
    let F : C(unitInterval × (Ω^ (Fin n) Z z), Ω^ (Fin n) Z z) :=
      ⟨fun t => GenLoop.symmAt i (w t.1),
        (continuous_symmAt i).comp (w.continuous.comp continuous_fst)⟩
    have h := continuous_catAt_family i (fun _ => halfSplit) continuous_const
      F ContinuousMap.snd
    simpa only [← transAt_eq_catAt, F, ContinuousMap.coe_mk,
      ContinuousMap.snd_apply, inverseTranslate_apply] using h
  map_zero_left t := by change inverseTranslate n i (w 0) t = _; rw [w.source]
  map_one_left t := by change inverseTranslate n i (w 1) t = _; rw [w.target]

/-- Normalization commutes with basepoint change along any path in a positive-dimensional loop space. -/
theorem normalizedClass_basepointChange (n : ℕ) [NeZero n] (i : Fin n)
    {a b : Ω^ (Fin n) Z z} (w : Path a b)
    (c : HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) a) :
    normalizedClass n i b (basepointChange w 1 c) = normalizedClass n i a c := by
  let H := inverseTranslationPathHomotopy n i w
  let t := homotopyTrack H a
  let p := (t.trans (w.map (inverseTranslate n i b).continuous)).trans (backtrackPath n i b)
  rw [normalizedClass_with_path n i a p]
  unfold normalizedClass
  rw [← basepointChange_map (inverseTranslate n i b) w 1 c]
  rw [basepointChange_trans, basepointChange_trans]
  simp only [Equiv.trans_apply]
  rw [basepointChange_homotopy H a 1 c]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.StableTraceBasepointNormalization
