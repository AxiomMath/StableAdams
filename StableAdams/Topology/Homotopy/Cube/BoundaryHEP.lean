module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.PastingDefs
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.Cube.OpenBox.Pasting

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy
open StableAdams.CubicalRelativeHomotopy StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension

universe u

namespace StableAdams.CubicalRelativeHomotopy

/-- Cube HEP at every universe, from an arbitrary supplied jar retraction `R`.
The extension is `H (x, t) = k (R.retract (splitAtLastComm.symm (x, t)))`, where `k` is the
pasted jar map from `jarPasting`. -/
theorem cubeHEPOfRetraction : OpenBoxPasting.CubeHEPOutput.{u} := by
  intro n R Y _ f h hcomp
  obtain ⟨k, hk1, hk2⟩ := StableAdams.CubicalRelativeHomotopy.jarPasting.{u} n Y f h hcomp
  -- coordinates of a point of the cube, read through `splitAtLastComm`
  have hcoord : ∀ (y : I^ Fin (n + 1)) (x : I^ Fin n) (t : I),
      Cube.splitAtLastComm y = (x, t) →
        (Cube.splitAtLast y).1 = t ∧ (Cube.splitAtLast y).2 = x := by
    intro y x t hy
    constructor
    · rw [Cube.splitAtLast_fst_eq, ← Cube.splitAtLastComm_snd_eq y, hy]
    · rw [Cube.splitAtLast_snd_eq, hy]
  let H : C(Q n × I, Y) :=
    ⟨fun p => k (R.retract (Cube.splitAtLastComm.symm p)),
      k.continuous.comp (R.retract.continuous.comp Cube.splitAtLastComm.symm.continuous)⟩
  refine ⟨H, ?_, ?_⟩
  · intro x
    have hy : Cube.splitAtLastComm (Cube.splitAtLastComm.symm (x, (0 : I))) = (x, 0) :=
      Homeomorph.apply_symm_apply _ _
    obtain ⟨h1, h2⟩ := hcoord _ x 0 hy
    have hmem : Cube.splitAtLastComm.symm (x, (0 : I)) ∈ Cube.boundaryJar (n + 1) :=
      Cube.mem_boundaryJar_iff_splitAtLast.mpr (Or.inl h1)
    have hret : (R.retract (Cube.splitAtLastComm.symm (x, (0 : I)))).val =
        Cube.splitAtLastComm.symm (x, (0 : I)) := R.fixes _ hmem
    have hz : (Cube.splitAtLast (R.retract (Cube.splitAtLastComm.symm (x, (0 : I)))).val).1 = 0 := by
      rw [hret]; exact h1
    show k (R.retract (Cube.splitAtLastComm.symm (x, (0 : I)))) = f x
    rw [hk1 _ hz, hret, h2]
  · intro s t
    have hy : Cube.splitAtLastComm (Cube.splitAtLastComm.symm (s.val, t)) = (s.val, t) :=
      Homeomorph.apply_symm_apply _ _
    obtain ⟨h1, h2⟩ := hcoord _ s.val t hy
    have hmem : Cube.splitAtLastComm.symm (s.val, t) ∈ Cube.boundaryJar (n + 1) :=
      Cube.mem_boundaryJar_iff_splitAtLast.mpr (Or.inr (by rw [h2]; exact s.2))
    have hret : (R.retract (Cube.splitAtLastComm.symm (s.val, t))).val =
        Cube.splitAtLastComm.symm (s.val, t) := R.fixes _ hmem
    have hz : Cube.splitAtLast (R.retract (Cube.splitAtLastComm.symm (s.val, t))).val = (t, s.val) := by
      rw [hret]; exact Prod.ext h1 h2
    show k (R.retract (Cube.splitAtLastComm.symm (s.val, t))) = h (s, t)
    exact hk2 _ s t hz

end StableAdams.CubicalRelativeHomotopy
