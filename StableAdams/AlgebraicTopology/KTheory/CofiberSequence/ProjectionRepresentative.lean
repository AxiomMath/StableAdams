module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Complement
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamilyRank
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One projection represents every reduced projection-cycle K₀ class

Every virtual K₀ class is a difference of two finite projection classes.
Replacing the negative projection with its orthogonal complement changes
that class by a full trivial projection, whose reduced part is zero. Thus
one finite projection family represents any pointed reduced class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X]

/-- Every virtual projection-cycle K₀ class is a difference of two actual
finite projection-family classes. -/
theorem exists_projection_diff (a : KZeroSpace X) :
    ∃ (m n : ℕ) (p : ProjectionFamily X (Fin m))
      (q : ProjectionFamily X (Fin n)),
      a = p.toKZero - q.toKZero := by
  refine AddLocalization.induction_on a ?_
  rintro ⟨u, v⟩
  obtain ⟨c, hc⟩ := VMonoid.mk_surjective u
  obtain ⟨d, hd⟩ := VMonoid.mk_surjective v.1
  let p : ProjectionFamily X (Fin c.size) :=
    ProjectionFamily.ofMatrixSection c.proj c.isProj
  let q : ProjectionFamily X (Fin d.size) :=
    ProjectionFamily.ofMatrixSection d.proj d.isProj
  have hp : p.toCycle = c := by
    apply Cycle.eq_of_proj_eq
    exact ProjectionFamily.toMatrixSection_ofMatrixSection c.proj c.isProj
  have hq : q.toCycle = d := by
    apply Cycle.eq_of_proj_eq
    exact ProjectionFamily.toMatrixSection_ofMatrixSection d.proj d.isProj
  refine ⟨c.size, d.size, p, q, ?_⟩
  have hmk :
      (AddLocalization.mk u v : KZeroSpace X) =
        Algebra.GrothendieckAddGroup.of u -
          Algebra.GrothendieckAddGroup.of v.1 := by
    rw [AddLocalization.mk_eq_addMonoidOf_mk'_apply]
    exact (eq_sub_iff_add_eq).2
      ((AddLocalization.addMonoidOf
        (⊤ : AddSubmonoid (VMonoid C(X, ℂ)))).mk'_spec u v)
  have hcd :
      (Algebra.GrothendieckAddGroup.of u -
        Algebra.GrothendieckAddGroup.of v.1 : KZeroSpace X) =
        KZero.mk c - KZero.mk d := by
    rw [← hc, ← hd]
    rfl
  have hpq : KZero.mk c - KZero.mk d = p.toKZero - q.toKZero := by
    change KZero.mk c - KZero.mk d =
      KZero.mk p.toCycle - KZero.mk q.toCycle
    rw [hp, hq]
  exact hmk.trans (hcd.trans hpq)

/-- The pointwise orthogonal complement of a projection family has the
complementary projection cycle in the ring of continuous functions. -/
theorem ProjectionFamily.complement_toCycle {n : ℕ}
    (p : ProjectionFamily X (Fin n)) :
    p.complement.toCycle = p.toCycle.complement := by
  apply Cycle.eq_of_proj_eq
  ext i j x
  change (1 - p x) i j =
    ((1 : Matrix (Fin n) (Fin n) C(X, ℂ)) i j) x - p x i j
  rw [Matrix.sub_apply]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- A finite projection and its orthogonal complement have the K₀ class of
one full trivial projection of the same matrix size. -/
theorem ProjectionFamily.toKZero_add_complement_eq_full {n : ℕ}
    (p : ProjectionFamily X (Fin n)) :
    p.toKZero + p.complement.toKZero = (fullFamily X n).toKZero := by
  change KZero.mk p.toCycle + KZero.mk p.complement.toCycle =
    KZero.mk (fullFamily X n).toCycle
  rw [← KZero.mk_add, ProjectionFamily.complement_toCycle, fullFamily_toCycle]
  exact KZero.mk_eq_mk_of_rel
    (Cycle.rel_of_rectMvN (Cycle.rectMvN_add_complement_full p.toCycle))

/-- A full trivial projection contributes no pointed reduced K₀ class. -/
theorem reducedPart_fullFamily_eq_zero (x : X) (n : ℕ) :
    KZeroSpace.reducedPart x (fullFamily X n).toKZero = 0 := by
  apply Subtype.ext
  change (fullFamily X n).toKZero -
    KZeroSpace.constant X
      (KZeroSpace.pointEval x (fullFamily X n).toKZero) = 0
  exact sub_eq_zero.mpr (fullFamily_toKZero_eq_constant n x)

/-- A class already in the reduced subgroup is fixed by taking its reduced
part again. -/
theorem reducedPart_reduced (x : X) (a : ReducedKZeroSpace X x) :
    KZeroSpace.reducedPart x a.1 = a := by
  apply Subtype.ext
  have ha : KZeroSpace.pointEval x a.1 = 0 := a.2
  change a.1 - KZeroSpace.constant X (KZeroSpace.pointEval x a.1) = a.1
  rw [ha, map_zero, sub_zero]

/-- Every pointed reduced K₀ class has one finite projection-family
representative after discarding a full trivial summand. -/
theorem reducedPart_projection_surjective (x : X)
    (a : ReducedKZeroSpace X x) :
    ∃ n : ℕ, ∃ p : ProjectionFamily X (Fin n),
      KZeroSpace.reducedPart x p.toKZero = a := by
  obtain ⟨m, n, p, q, ha⟩ := exists_projection_diff a.1
  let P : ProjectionFamily X (Fin (m + n)) := p.blockDirectSum q.complement
  have hP : P.toKZero = p.toKZero + q.complement.toKZero :=
    ProjectionFamily.toKZero_blockDirectSum p q.complement
  have hcomp := ProjectionFamily.toKZero_add_complement_eq_full q
  have hrepr : a.1 = P.toKZero - (fullFamily X n).toKZero := by
    rw [ha, hP, ← hcomp]
    abel
  refine ⟨m + n, P, ?_⟩
  have hred := congrArg (KZeroSpace.reducedPart x) hrepr
  rw [reducedPart_reduced, map_sub,
    reducedPart_fullFamily_eq_zero, sub_zero] at hred
  exact hred.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
