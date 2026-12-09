module

public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.TimeSlice
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.OfHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite projection families over a compact product with a contractible factor

A finite projection on X × Y for compact X and compact contractible Y is
isomorphic, at its original finite matrix size, to the pullback of any
chosen time slice on X. This supplies the hemisphere frames needed for a
parametric X × S² clutching construction; it does not supply the clutching
comparison or a Bott inverse law.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

namespace ProjectionFamily

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [ContractibleSpace Y] {n : ℕ}

/-- The projection to the compact parameter space. -/
def parameterFirst : C(X × Y, X) :=
  ⟨Prod.fst, continuous_fst⟩

/-- A finite projection over X × a compact contractible space is actually
isomorphic to the pullback of any one slice, with no stabilizer. -/
theorem nonempty_projectionIso_pullback_timeSlice
    (P : ProjectionFamily (X × Y) (Fin n)) (y₀ : Y) :
    Nonempty (ProjectionIso P
      ((P.timeSlice y₀).pullback (parameterFirst (X := X) (Y := Y)))) := by
  let : Nonempty Y := ⟨y₀⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have hconst : (ContinuousMap.const Y y).Homotopic
      (ContinuousMap.const Y y₀) :=
    ContinuousMap.homotopic_const_iff.mpr
      (PathConnectedSpace.joined y y₀)
  obtain ⟨H⟩ := hy.trans hconst
  let F : C((X × Y) × unitInterval, X × Y) :=
    ⟨fun z => (z.1.1, H (z.2, z.1.2)),
      (continuous_fst.comp continuous_fst).prodMk
        (H.continuous.comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))⟩
  let Q : ProjectionFamily ((X × Y) × unitInterval) (Fin n) := P.pullback F
  have hzero : Q.timeSlice 0 = P := by
    apply ProjectionFamily.ext
    intro xy
    change P (xy.1, H (0, xy.2)) = P xy
    simp
  have hone : Q.timeSlice 1 =
      (P.timeSlice y₀).pullback (parameterFirst (X := X) (Y := Y)) := by
    apply ProjectionFamily.ext
    intro xy
    change P (xy.1, H (1, xy.2)) = P (xy.1, y₀)
    simp
  obtain ⟨e⟩ := Q.timeSliceProjectionIso_zero_one
  rw [hzero, hone] at e
  exact ⟨e⟩

end ProjectionFamily
end StableAdams.SphereKTheory.ComplexTopologicalKTheory
