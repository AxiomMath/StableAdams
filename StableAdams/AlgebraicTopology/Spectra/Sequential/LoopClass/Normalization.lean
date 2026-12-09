module

public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval Topology Topology.Homotopy
open Topology StableAdams.ArithmeticFractureSquare.Serre
universe u v
noncomputable section
namespace StableAdams.MappingTorusLoopClass

variable {X : Type u} [TopologicalSpace X] {x y : X}

theorem basepointChange_loop_of_comm
    (hc : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (p : Path x x) (a : HomotopyGroup (Fin 1) X x) :
    basepointChange p 1 a = a := by
  let l := (genLoopEquivOfUnique (Fin 1)).symm p
  have hp : genLoopEquivOfUnique (Fin 1) l = p := Equiv.apply_symm_apply _ p
  rw [← hp, basepointChange_loop, ordAct_one_eq_conj]
  change hcls l * a * (hcls l)⁻¹ = a
  rw [hc (hcls l) a, mul_assoc, mul_inv_cancel, mul_one]

theorem basepointChange_one_independent
    (hc : ∀ a b : HomotopyGroup (Fin 1) X y, a * b = b * a)
    (p q : Path x y) (a : HomotopyGroup (Fin 1) X x) :
    basepointChange p 1 a = basepointChange q 1 a := by
  have h := basepointChange_loop_of_comm hc (q.symm.trans p) (basepointChange q 1 a)
  rw [basepointChange_trans] at h
  simpa only [Equiv.trans_apply, ← basepointChange_symm,
    Equiv.symm_apply_apply] using h

variable {Z : Type u} [TopologicalSpace Z] {z : Z}

theorem loop_space_piOne_comm (n : ℕ) [NeZero n]
    (a b : HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) GenLoop.const) : a * b = b * a := by
  have hn : 1 < n + 1 := by have := NeZero.pos n; omega
  let : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply (loopsHomotopyGroupMulEquiv z 1 n).injective
  simpa only [map_mul] using mul_comm
    ((loopsHomotopyGroupMulEquiv z 1 n) a) ((loopsHomotopyGroupMulEquiv z 1 n) b)

def inverseTranslate (n : ℕ) (i : Fin n) (a : Ω^ (Fin n) Z z) :
    C(Ω^ (Fin n) Z z, Ω^ (Fin n) Z z) :=
  transLeft i (GenLoop.symmAt i a)

theorem inverseTranslate_apply (n : ℕ) (i : Fin n) (a b : Ω^ (Fin n) Z z) :
    inverseTranslate n i a b = GenLoop.transAt i (GenLoop.symmAt i a) b := rfl

theorem inverseTranslate_joined (n : ℕ) [NeZero n] (i : Fin n)
    (a : Ω^ (Fin n) Z z) :
    Joined (inverseTranslate n i a a) GenLoop.const := by
  rw [← genLoop_homotopic_iff_joined, ← hcls_eq_iff, inverseTranslate_apply,
    ← hcls_mul i, ← hcls_inv i, hcls_const, mul_inv_cancel]

def backtrackPath (n : ℕ) [NeZero n] (i : Fin n) (a : Ω^ (Fin n) Z z) :
    Path (inverseTranslate n i a a) GenLoop.const :=
  Classical.choice (inverseTranslate_joined n i a)

def normalizedClass (n : ℕ) [NeZero n] (i : Fin n) (a : Ω^ (Fin n) Z z)
    (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) a) :
    HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) GenLoop.const :=
  basepointChange (backtrackPath n i a) 1
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (inverseTranslate n i a) rfl b)

theorem normalizedClass_with_path (n : ℕ) [NeZero n] (i : Fin n)
    (a : Ω^ (Fin n) Z z) (p : Path (inverseTranslate n i a a) GenLoop.const)
    (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) a) :
    normalizedClass n i a b =
      basepointChange p 1 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (inverseTranslate n i a) rfl b) :=
  basepointChange_one_independent (loop_space_piOne_comm n) _ _ _

def inverseTranslateHomotopy (n : ℕ) (i : Fin n) {a a' : Ω^ (Fin n) Z z}
    (δ : Path a a') : (inverseTranslate n i a).Homotopy (inverseTranslate n i a') where
  toFun point := inverseTranslate n i (δ point.1) point.2
  continuous_toFun := by
    let family : C(I × Ω^ (Fin n) Z z, Ω^ (Fin n) Z z) :=
      ⟨fun point ↦ GenLoop.symmAt i (δ point.1),
        (continuous_symmAt i).comp (δ.continuous.comp continuous_fst)⟩
    simp only [inverseTranslate_apply, transAt_eq_catAt]
    exact continuous_catAt_family i (fun _ ↦ halfSplit) continuous_const family
      ⟨Prod.snd, continuous_snd⟩
  map_zero_left loop := congrArg (fun arg ↦ inverseTranslate n i arg loop) δ.source
  map_one_left loop := congrArg (fun arg ↦ inverseTranslate n i arg loop) δ.target

theorem normalizedClass_basepointChange (n : ℕ) [NeZero n] (i : Fin n)
    {a a' : Ω^ (Fin n) Z z} (δ : Path a a')
    (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) a) :
    normalizedClass n i a' (basepointChange δ 1 b) = normalizedClass n i a b := by
  let track := homotopyTrack (inverseTranslateHomotopy n i δ) a
  let image := δ.map (inverseTranslate n i a').continuous
  let tail := backtrackPath n i a'
  rw [normalizedClass_with_path n i a (track.trans (image.trans tail)),
    normalizedClass_with_path n i a' tail]
  simp only [basepointChange_trans, Equiv.trans_apply]
  rw [basepointChange_homotopy (inverseTranslateHomotopy n i δ) a 1 b]
  exact congrArg (basepointChange tail 1) (basepointChange_map (inverseTranslate n i a') δ 1 b).symm

end StableAdams.MappingTorusLoopClass
