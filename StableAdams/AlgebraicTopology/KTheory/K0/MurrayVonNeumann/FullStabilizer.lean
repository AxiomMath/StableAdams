module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Star
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.RectangularEquiv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.StableCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full trivial stabilizers in projection-cycle K₀

Over complex continuous functions, a projection plus its orthogonal complement
is equivalent to a full identity projection. Thus the arbitrary common
projection that appears in Grothendieck-group equality can be replaced by a
full trivial projection. This reduces Bott-class detection to cancellation of
a common trivial summand; it does not prove that cancellation.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open scoped Matrix

variable {X : Type*} [TopologicalSpace X]

namespace Cycle

/-- The full trivial projection cycle of rank `n`. -/
noncomputable def full (n : ℕ) : Cycle C(X, ℂ) :=
  ⟨n, 1, IsStarProjection.one _⟩

/-- The orthogonal complement of a projection cycle. -/
noncomputable def complement (z : Cycle C(X, ℂ)) : Cycle C(X, ℂ) :=
  ⟨z.size, 1 - z.proj, z.isProj.one_sub⟩

/-- A projection cycle and its complement are rectangularly equivalent to
one full trivial cycle. -/
theorem rectMvN_add_complement_full (z : Cycle C(X, ℂ)) :
    RectMvN (z + z.complement) (full (X := X) z.size) := by
  obtain ⟨n, p, hp⟩ := z
  have hpq : p * (1 - p) = 0 := hp.mul_one_sub_self
  have h := rectMvN_add_of_mul_eq_zero hp hp.one_sub hpq
  have hsum : p + (1 - p) = (1 : Matrix (Fin n) (Fin n) C(X, ℂ)) := by
    abel
  have heq :
      (⟨n, p + (1 - p), hp.add hp.one_sub hpq⟩ : Cycle C(X, ℂ)) =
        full (X := X) n := eq_of_proj_eq hsum
  exact heq ▸ h

end Cycle

/-- Equality of two complex projection-cycle K₀ classes is witnessed by a
single rectangular equivalence after adding a full trivial cycle. -/
theorem KZero.mk_eq_iff_exists_full_rectMvN (x y : Cycle C(X, ℂ)) :
    KZero.mk x = KZero.mk y ↔
      ∃ n : ℕ, Cycle.RectMvN (x + Cycle.full (X := X) n)
        (y + Cycle.full (X := X) n) := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (KZero.mk_eq_iff_exists_rectMvN x y).mp h
    let zc := z.complement
    have hc : Cycle.RectMvN (z + zc) (Cycle.full (X := X) z.size) :=
      Cycle.rectMvN_add_complement_full z
    have hleft : Cycle.RectMvN (x + (z + zc))
        (x + Cycle.full (X := X) z.size) :=
      Cycle.RectMvN.add (Cycle.RectMvN.refl x) hc
    have hright : Cycle.RectMvN (y + (z + zc))
        (y + Cycle.full (X := X) z.size) :=
      Cycle.RectMvN.add (Cycle.RectMvN.refl y) hc
    have hassocx : Cycle.RectMvN ((x + z) + zc) (x + (z + zc)) :=
      Cycle.RectMvN.of_rel (Cycle.rel_add_assoc x z zc)
    have hassocy : Cycle.RectMvN ((y + z) + zc) (y + (z + zc)) :=
      Cycle.RectMvN.of_rel (Cycle.rel_add_assoc y z zc)
    exact ⟨z.size, hleft.symm.trans <| hassocx.symm.trans <|
      (Cycle.RectMvN.add hz (Cycle.RectMvN.refl zc)).trans <|
      hassocy.trans hright⟩
  · rintro ⟨n, h⟩
    exact (KZero.mk_eq_iff_exists_rectMvN x y).mpr ⟨Cycle.full (X := X) n, h⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
