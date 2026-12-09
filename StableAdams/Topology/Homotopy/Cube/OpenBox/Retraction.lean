module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.ScalarLawsDefs
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.Cube.OpenBox.ScalarLaws

@[expose] public section

open scoped unitInterval Topology
open StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionFormula StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionEstimates

namespace StableAdams.CubicalRelativeHomotopy

namespace OpenBoxRetractionCoordinates

/-- Scalar laws, shorthand. -/
private theorem sl : ScalarLaws := OpenBoxRetractionFormula.scalarLaws

/-- The space coordinate as an element of the unit interval. -/
noncomputable def spaceI {n : ℕ} (p : Q n × I) (i : Fin n) : I :=
  ⟨spaceValue p i, sl.space_bounds n p i⟩

/-- The time coordinate as an element of the unit interval. -/
noncomputable def timeI {n : ℕ} (p : Q n × I) : I :=
  ⟨timeValue p, ⟨(sl.time_bounds n p).1, (sl.time_bounds n p).2.1.trans (sl.time_bounds n p).2.2⟩⟩

/-- The point of the cube given by the formulas. -/
noncomputable def pack {n : ℕ} (p : Q n × I) : Q (n + 1) :=
  Cube.splitAtLastComm.symm (fun i ↦ spaceI p i, timeI p)

theorem pack_mem {n : ℕ} (p : Q n × I) : pack p ∈ Cube.boundaryJar (n + 1) := by
  rw [Cube.mem_boundaryJar_iff_splitAtLast]
  have h : Cube.splitAtLastComm (pack p) = (fun i ↦ spaceI p i, timeI p) :=
    Cube.splitAtLastComm.apply_symm_apply _
  rw [Cube.splitAtLast_snd_eq, Cube.splitAtLast_fst_eq, ← Cube.splitAtLastComm_snd_eq (pack p), h]
  rcases sl.range_alternative n p with h0 | ⟨i, hi⟩
  · left; exact Subtype.ext h0
  · right
    refine ⟨i, ?_⟩
    rcases hi with hi | hi
    · left; exact Subtype.ext hi
    · right; exact Subtype.ext hi

theorem continuous_pack (n : ℕ) : Continuous (fun p : Q n × I ↦ pack p) := by
  unfold pack
  refine Cube.splitAtLastComm.symm.continuous.comp (Continuous.prodMk ?_ ?_)
  · refine continuous_pi fun i ↦ ?_
    exact Continuous.subtype_mk (sl.space_continuous n i) _
  · exact Continuous.subtype_mk (sl.time_continuous n) _

theorem pack_eq_of_denominator {n : ℕ} (p : Q n × I) (hd : denominator p = 1) :
    pack p = Cube.splitAtLastComm.symm p := by
  apply Cube.splitAtLastComm.injective
  rw [Cube.splitAtLastComm.apply_symm_apply]
  have h : Cube.splitAtLastComm (pack p) = (fun i ↦ spaceI p i, timeI p) :=
    Cube.splitAtLastComm.apply_symm_apply _
  rw [h]
  refine Prod.ext (funext fun i ↦ Subtype.ext ?_) (Subtype.ext ?_)
  · show spaceValue p i = _
    simp [spaceValue, hd, z]
  · show timeValue p = _
    simp [timeValue, hd]

end OpenBoxRetractionCoordinates

open OpenBoxRetractionCoordinates in
noncomputable def directJarRetraction : ∀ n : ℕ, StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension.JarRetraction n :=
  fun n ↦
  { retract :=
      ⟨fun y ↦ ⟨pack (Cube.splitAtLastComm y), pack_mem _⟩,
        Continuous.subtype_mk
          ((continuous_pack n).comp Cube.splitAtLastComm.continuous) _⟩
    fixes := by
      intro y hy
      show pack (Cube.splitAtLastComm y) = y
      have hd : denominator (Cube.splitAtLastComm y) = 1 := by
        rw [Cube.mem_boundaryJar_iff_splitAtLast, Cube.splitAtLast_snd_eq,
          Cube.splitAtLast_fst_eq, ← Cube.splitAtLastComm_snd_eq y] at hy
        rcases hy with h | h
        · have : Cube.splitAtLastComm y = ((Cube.splitAtLastComm y).1, (0 : I)) :=
            Prod.ext rfl h
          rw [this]; exact sl.bottom_denominator n _
        · exact sl.side_denominator n _ h
      rw [pack_eq_of_denominator _ hd]
      exact Cube.splitAtLastComm.symm_apply_apply y }

end StableAdams.CubicalRelativeHomotopy
