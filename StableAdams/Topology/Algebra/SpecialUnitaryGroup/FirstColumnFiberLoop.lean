module

public import StableAdams.Topology.Algebra.SpecialUnitaryGroup.FirstColumnFiber
public import StableAdams.Topology.Sphere.Hemisphere.Equator
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Literal circle loops in the first-column SU fiber

A circle loop whose matrices fix the first standard column factors through
an exact smaller special unitary matrix group. The SU(2) base case contracts
such loops in the first nontrivial larger group SU(3).
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

/-- Extract an actual circle loop in the smaller special unitary group. -/
def fixedLoopTail (n : ℕ)
    (f : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ))
    (hf : ∀ z, FixesFirstColumn n (f z)) :
    C(CircleOne, Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  refine ⟨fun z => fiberTail n ⟨f z, hf z⟩, ?_⟩
  apply (continuous_fiberTail n).comp
  exact Continuous.subtype_mk f.continuous _

/-- Reassembling that smaller loop recovers the original matrix loop exactly. -/
theorem fixedLoopTail_reassemble (n : ℕ)
    (f : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ))
    (hf : ∀ z, FixesFirstColumn n (f z)) (z : CircleOne) :
    tailEmbed n (fixedLoopTail n f hf z) = f z :=
  tailEmbed_fiberTail_eq n ⟨f z, hf z⟩

/-- Contracting the smaller circle loop contracts the original fixed-column loop. -/
theorem fixedLoop_homotopic_one_of_tail (n : ℕ)
    (f : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ))
    (hf : ∀ z, FixesFirstColumn n (f z))
    (htail : (fixedLoopTail n f hf).Homotopic
      (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin n) ℂ))) :
    f.Homotopic
      (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)) := by
  let e : C(Matrix.specialUnitaryGroup (Fin n) ℂ,
      Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    ⟨tailEmbed n, continuous_tailEmbed n⟩
  have h := (ContinuousMap.Homotopic.refl e).comp htail
  have hleft : e.comp (fixedLoopTail n f hf) = f := by
    apply ContinuousMap.ext
    intro z
    exact fixedLoopTail_reassemble n f hf z
  have hright : e.comp
      (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin n) ℂ)) =
      ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) := by
    apply ContinuousMap.ext
    intro z
    exact tailEmbed_one n
  rw [hleft, hright] at h
  exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock
