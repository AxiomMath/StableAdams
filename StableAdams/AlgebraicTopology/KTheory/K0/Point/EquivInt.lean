module

public import StableAdams.AlgebraicTopology.KTheory.K0.Point.RankClassification
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Positivity.Finset
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Trace

@[expose] public section

/-!
# Scalar complex projection-cycle K₀

Every finite complex projection is equivalent to a full identity projection,
so its K₀ class is a nonnegative multiple of the rank-one unit. Group
completion is therefore an infinite cyclic additive group.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open Matrix

/-- Full scalar projection cycles add by block sum. -/
theorem Cycle.fullScalar_add (m n : ℕ) :
    Cycle.fullScalar (m + n) = Cycle.fullScalar m + Cycle.fullScalar n := by
  apply Cycle.eq_of_proj_eq
  change (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℂ) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0
        (1 : Matrix (Fin n) (Fin n) ℂ))
  rw [Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- The full rank-`n` scalar projection represents `n` copies of the unit. -/
theorem KZero.mk_fullScalar_eq_nsmul (n : ℕ) :
    KZero.mk (Cycle.fullScalar n) = n • KZero.unitClass ℂ := by
  induction n with
  | zero =>
      have hzero : Cycle.fullScalar 0 =
          (⟨0, 0, IsStarProjection.zero _⟩ : Cycle ℂ) :=
        Cycle.eq_of_proj_eq (Subsingleton.elim _ _)
      rw [hzero, KZero.mk_zero_proj]
      simp
  | succ n ih =>
      calc
        KZero.mk (Cycle.fullScalar (n + 1)) =
            KZero.mk (Cycle.fullScalar n + Cycle.fullScalar 1) := by
              rw [Cycle.fullScalar_add]
        _ = n • KZero.unitClass ℂ + KZero.unitClass ℂ := by
              rw [KZero.mk_add, ih]
              rfl
        _ = (n + 1) • KZero.unitClass ℂ := by rw [add_nsmul, one_nsmul]

/-- A scalar complex projection-cycle class is its natural rank times `[1]`. -/
theorem KZero.mk_scalar_eq_rank_nsmul (x : Cycle ℂ) :
    KZero.mk x = x.proj.rank • KZero.unitClass ℂ := by
  rw [← KZero.mk_fullScalar_eq_nsmul]
  exact KZero.mk_eq_mk_of_rel
    (Cycle.rel_of_rectMvN (Cycle.scalar_rectMvN_full_rank x))

/-- The scalar complex projection-cycle K₀ group is additively isomorphic to
`ℤ`; the inverse sends `k` to `k` copies of the rank-one unit. -/
noncomputable def scalarKZeroEquivInt : KZero ℂ ≃+ ℤ := by
  let f : ℤ →+ KZero ℂ := (zmultiplesHom (KZero ℂ)) (KZero.unitClass ℂ)
  have hinj : Function.Injective f := by
    intro a b hab
    apply KZero.zsmul_unitClass_injective (R := ℂ)
    simpa only [f, zmultiplesHom_apply] using hab
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ AddSubgroup.zmultiples (KZero.unitClass ℂ) := by
      apply KZero.mem_of_forall_mk_mem (S := AddSubgroup.zmultiples (KZero.unitClass ℂ))
      intro x
      rw [KZero.mk_scalar_eq_rank_nsmul]
      exact AddSubgroup.nsmul_mem_zmultiples (KZero.unitClass ℂ) x.proj.rank
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨k, by simpa only [f, zmultiplesHom_apply] using hk⟩
  exact (AddEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- The scalar rank-one unit corresponds to `1`. -/
theorem scalarKZeroEquivInt_unit :
    scalarKZeroEquivInt (KZero.unitClass ℂ) = 1 := by
  have h : scalarKZeroEquivInt.symm (1 : ℤ) = KZero.unitClass ℂ := by
    change ((zmultiplesHom (KZero ℂ)) (KZero.unitClass ℂ)) 1 = KZero.unitClass ℂ
    simp only [zmultiplesHom_apply, one_zsmul]
  rw [← h]
  simp

/-- Under the scalar classification, a projection-cycle class is its matrix rank. -/
theorem scalarKZeroEquivInt_mk (x : Cycle ℂ) :
    scalarKZeroEquivInt (KZero.mk x) = (x.proj.rank : ℤ) := by
  rw [KZero.mk_scalar_eq_rank_nsmul, map_nsmul, scalarKZeroEquivInt_unit]
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
