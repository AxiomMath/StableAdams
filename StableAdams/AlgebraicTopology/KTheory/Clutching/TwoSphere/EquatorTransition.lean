module

public import StableAdams.Topology.Sphere.Hemisphere.Equator
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StablePadding
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A finite unitary transition on the exact equator

An arbitrary finite projection family on the literal two-sphere is stably
trivial on each closed hemisphere. Enlarge their full stabilizers to a common
size. The two resulting equator isomorphisms give an automorphism of a full
trivial family, hence a continuous circle of finite unitary matrices.

No winding classification or S² K₀ surjectivity is asserted here.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

/-- The common finite projection family on the equator. -/
def equatorRestriction {m : ℕ} (p : ProjectionFamily SphereTwo (Fin m)) :
    ProjectionFamily Equator (Fin m) :=
  ProjectionFamily.pullback equatorToUpper (upperRestriction p)

/-- A pair of aligned stable trivializations on the upper and lower
closed hemispheres. Both use the same finite full stabilizer, so their
restrictions compose into a change of trivialization on the equator. -/
structure StableClutching {m : ℕ} (p : ProjectionFamily SphereTwo (Fin m))
    (z : Equator) where
  stabilizer : ℕ
  upper : ProjectionIso
    ((upperRestriction p).blockDirectSum (fullFamily Upper stabilizer))
    ((fullFamily Upper (p z.1).rank).blockDirectSum (fullFamily Upper stabilizer))
  lower : ProjectionIso
    ((lowerRestriction p).blockDirectSum (fullFamily Lower stabilizer))
    ((fullFamily Lower (p z.1).rank).blockDirectSum (fullFamily Lower stabilizer))

/-- Each finite sphere projection family admits two aligned stable
trivializations on the actual closed hemispheres. -/
theorem stableClutching_nonempty {m : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) (z : Equator) :
    Nonempty (StableClutching p z) := by
  obtain ⟨ku, ⟨eu⟩⟩ := upperRestriction_stableProjectionIso_full p (equatorToUpper z)
  obtain ⟨kl, ⟨el⟩⟩ := lowerRestriction_stableProjectionIso_full p (equatorToLower z)
  have hrankUpper : ((upperRestriction p) (equatorToUpper z)).rank =
      (p z.1).rank := rfl
  have hrankLower : ((lowerRestriction p) (equatorToLower z)).rank =
      (p z.1).rank := rfl
  rw [hrankUpper] at eu
  rw [hrankLower] at el
  obtain ⟨euPad⟩ := ProjectionIso.addFull eu kl
  obtain ⟨elPad⟩ := ProjectionIso.addFull el ku
  rw [Nat.add_comm kl ku] at elPad
  exact ⟨{ stabilizer := ku + kl, upper := euPad, lower := elPad }⟩

/-- The subtype of finite complex unitary matrices, used as the codomain of
the literal equator circle transition. -/
abbrev UnitaryMatrices (n : ℕ) : Type :=
  {U : Matrix (Fin n) (Fin n) ℂ // Uᴴ * U = 1 ∧ U * Uᴴ = 1}

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
