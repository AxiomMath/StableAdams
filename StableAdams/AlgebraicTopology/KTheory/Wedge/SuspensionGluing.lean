module

public import StableAdams.AlgebraicTopology.KTheory.Wedge.SuspensionArms
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionRepresentative
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableOfKZeroEq
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StablePadding
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Stable projection gluing on the suspended fat wedge

The two suspended arms meet along a meridian, so the correcting full-target
unitary is a continuous function of suspension time.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.HopfSuspensionHemisphere
open Matrix
open scoped Matrix

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private noncomputable def glueSuspendedTrivialIso [T2Space X] [T2Space Y]
    (x₀ : X) (y₀ : Y) {m n : ℕ}
    (p : ProjectionFamily (Suspension (Space x₀ y₀)) (Fin m))
    (eX : ProjectionIso
      (ProjectionFamily.pullback (suspensionFirstAxis x₀ y₀) p)
      (fullFamily (Suspension X) n))
    (eY : ProjectionIso
      (ProjectionFamily.pullback (suspensionSecondAxis x₀ y₀) p)
      (fullFamily (Suspension Y) n)) :
    ProjectionIso p (fullFamily (Suspension (Space x₀ y₀)) n) := by
  classical
  let U : unitInterval → Matrix (Fin n) (Fin m) ℂ :=
    fun t => eX.hom (Suspension.mk t x₀)
  let V : unitInterval → Matrix (Fin n) (Fin m) ℂ :=
    fun t => eY.hom (Suspension.mk t y₀)
  let P : unitInterval → Matrix (Fin m) (Fin m) ℂ :=
    fun t => p (Suspension.mk t (wedgePoint x₀ y₀))
  have hUP (t : unitInterval) : (U t)ᴴ * U t = P t := by
    simpa only [U, P, ProjectionFamily.pullback_apply,
      suspensionFirstAxis, Suspension.map_mk, firstAxis_basepoint]
      using eX.adjoint_mul (Suspension.mk t x₀)
  have hVP (t : unitInterval) : (V t)ᴴ * V t = P t := by
    simpa only [V, P, ProjectionFamily.pullback_apply,
      suspensionSecondAxis, Suspension.map_mk, secondAxis_basepoint]
      using eY.adjoint_mul (Suspension.mk t y₀)
  have hUfull (t : unitInterval) : U t * (U t)ᴴ = 1 := by
    simpa only [U, fullFamily_apply] using eX.mul_adjoint (Suspension.mk t x₀)
  have hVfull (t : unitInterval) : V t * (V t)ᴴ = 1 := by
    simpa only [V, fullFamily_apply] using eY.mul_adjoint (Suspension.mk t y₀)
  have hUright (t : unitInterval) : U t * P t = U t := by
    calc
      U t * P t = U t * ((U t)ᴴ * U t) := by rw [hUP]
      _ = (U t * (U t)ᴴ) * U t := by rw [Matrix.mul_assoc]
      _ = U t := by rw [hUfull, Matrix.one_mul]
  have hVright (t : unitInterval) : V t * P t = V t := by
    calc
      V t * P t = V t * ((V t)ᴴ * V t) := by rw [hVP]
      _ = (V t * (V t)ᴴ) * V t := by rw [Matrix.mul_assoc]
      _ = V t := by rw [hVfull, Matrix.one_mul]
  let T : unitInterval → Matrix (Fin n) (Fin n) ℂ := fun t => U t * (V t)ᴴ
  have hTcont : Continuous T := by
    have hmX : Continuous (fun t : unitInterval => Suspension.mk t x₀) :=
      Suspension.continuous_mk.comp (continuous_id.prodMk continuous_const)
    have hmY : Continuous (fun t : unitInterval => Suspension.mk t y₀) :=
      Suspension.continuous_mk.comp (continuous_id.prodMk continuous_const)
    exact (eX.continuous_hom.comp hmX).matrix_mul
      (eY.continuous_hom.comp hmY).matrix_conjTranspose
  have hTleft (t : unitInterval) : (T t)ᴴ * T t = 1 := by
    calc
      (T t)ᴴ * T t = V t * ((U t)ᴴ * U t) * (V t)ᴴ := by
        dsimp [T]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = V t * P t * (V t)ᴴ := by rw [hUP]
      _ = V t * (V t)ᴴ := by rw [hVright]
      _ = 1 := hVfull t
  have hTright (t : unitInterval) : T t * (T t)ᴴ = 1 := by
    calc
      T t * (T t)ᴴ = U t * ((V t)ᴴ * V t) * (U t)ᴴ := by
        dsimp [T]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = U t * P t * (U t)ᴴ := by rw [hVP]
      _ = U t * (U t)ᴴ := by rw [hUright]
      _ = 1 := hUfull t
  have hTmatch (t : unitInterval) : T t * V t = U t := by
    calc
      T t * V t = U t * ((V t)ᴴ * V t) := by
        dsimp [T]
        rw [Matrix.mul_assoc]
      _ = U t * P t := by rw [hVP]
      _ = U t := hUright t
  let FX : Suspension (Space x₀ y₀) → Matrix (Fin n) (Fin m) ℂ :=
    fun z => eX.hom (suspensionWedgeFirst x₀ y₀ z)
  let FY : Suspension (Space x₀ y₀) → Matrix (Fin n) (Fin m) ℂ :=
    fun z => T (suspensionTime z) * eY.hom (suspensionWedgeSecond x₀ y₀ z)
  have hFX : Continuous FX :=
    eX.continuous_hom.comp (suspensionWedgeFirst x₀ y₀).continuous
  have hFY : Continuous FY :=
    (hTcont.comp continuous_suspensionTime).matrix_mul
      (eY.continuous_hom.comp (suspensionWedgeSecond x₀ y₀).continuous)
  have hmatch (z : Suspension (Space x₀ y₀))
      (ha : z ∈ FirstSuspendedArm x₀ y₀)
      (hb : z ∈ SecondSuspendedArm x₀ y₀) : FX z = FY z := by
    obtain ⟨ha', hb'⟩ := suspendedArms_intersection_meridians x₀ y₀ z ha hb
    change eX.hom (suspensionWedgeFirst x₀ y₀ z) =
      T (suspensionTime z) * eY.hom (suspensionWedgeSecond x₀ y₀ z)
    rw [show suspensionWedgeFirst x₀ y₀ z = Suspension.mk (suspensionTime z) x₀
      from ha',
      show suspensionWedgeSecond x₀ y₀ z = Suspension.mk (suspensionTime z) y₀
      from hb']
    exact (hTmatch (suspensionTime z)).symm
  let H : Suspension (Space x₀ y₀) → Matrix (Fin n) (Fin m) ℂ :=
    fun z => if z ∈ FirstSuspendedArm x₀ y₀ then FX z else FY z
  have hHA : ContinuousOn H (FirstSuspendedArm x₀ y₀) :=
    hFX.continuousOn.congr (by
      intro z hz
      simp [H, hz])
  have hHB : ContinuousOn H (SecondSuspendedArm x₀ y₀) :=
    hFY.continuousOn.congr (by
      intro z hz
      by_cases ha : z ∈ FirstSuspendedArm x₀ y₀
      · simp [H, ha, hmatch z ha hz]
      · simp [H, ha])
  have hH : Continuous H := by
    have hU := hHA.union_of_isClosed hHB
      (isClosed_firstSuspendedArm x₀ y₀) (isClosed_secondSuspendedArm x₀ y₀)
    rw [suspendedArms_cover] at hU
    exact continuousOn_univ.mp hU
  refine {
    hom := H
    continuous_hom := hH
    adjoint_mul := ?_
    mul_adjoint := ?_
  }
  · intro z
    by_cases ha : z ∈ FirstSuspendedArm x₀ y₀
    · have hw := suspendedFirstAxis_retract x₀ y₀ z ha
      have hvalue : H z = eX.hom (suspensionWedgeFirst x₀ y₀ z) := by
        simp [H, ha, FX]
      rw [hvalue]
      have he := eX.adjoint_mul (suspensionWedgeFirst x₀ y₀ z)
      change (eX.hom (suspensionWedgeFirst x₀ y₀ z))ᴴ *
        eX.hom (suspensionWedgeFirst x₀ y₀ z) =
          p (suspensionFirstAxis x₀ y₀
            (suspensionWedgeFirst x₀ y₀ z)) at he
      change suspensionFirstAxis x₀ y₀ (suspensionWedgeFirst x₀ y₀ z) = z at hw
      rw [hw] at he
      exact he
    · have hb : z ∈ SecondSuspendedArm x₀ y₀ := by
        have hcov : z ∈ FirstSuspendedArm x₀ y₀ ∪
            SecondSuspendedArm x₀ y₀ := by
          rw [suspendedArms_cover]
          trivial
        rcases hcov with h | h
        · exact False.elim (ha h)
        · exact h
      have hw := suspendedSecondAxis_retract x₀ y₀ z hb
      have hvalue : H z = T (suspensionTime z) *
          eY.hom (suspensionWedgeSecond x₀ y₀ z) := by
        simp [H, ha, FY]
      rw [hvalue]
      calc
        (T (suspensionTime z) * eY.hom (suspensionWedgeSecond x₀ y₀ z))ᴴ *
            (T (suspensionTime z) * eY.hom (suspensionWedgeSecond x₀ y₀ z)) =
          (eY.hom (suspensionWedgeSecond x₀ y₀ z))ᴴ *
            ((T (suspensionTime z))ᴴ * T (suspensionTime z)) *
              eY.hom (suspensionWedgeSecond x₀ y₀ z) := by
                rw [Matrix.conjTranspose_mul]
                simp only [Matrix.mul_assoc]
        _ = (eY.hom (suspensionWedgeSecond x₀ y₀ z))ᴴ *
              eY.hom (suspensionWedgeSecond x₀ y₀ z) := by
                rw [hTleft, Matrix.mul_one]
        _ = p z := by
          have he := eY.adjoint_mul (suspensionWedgeSecond x₀ y₀ z)
          change (eY.hom (suspensionWedgeSecond x₀ y₀ z))ᴴ *
            eY.hom (suspensionWedgeSecond x₀ y₀ z) =
              p (suspensionSecondAxis x₀ y₀
                (suspensionWedgeSecond x₀ y₀ z)) at he
          change suspensionSecondAxis x₀ y₀ (suspensionWedgeSecond x₀ y₀ z) = z at hw
          rw [hw] at he
          exact he
  · intro z
    by_cases ha : z ∈ FirstSuspendedArm x₀ y₀
    · have hvalue : H z = eX.hom (suspensionWedgeFirst x₀ y₀ z) := by
        simp [H, ha, FX]
      rw [hvalue, eX.mul_adjoint, fullFamily_apply, fullFamily_apply]
    · have hvalue : H z = T (suspensionTime z) *
          eY.hom (suspensionWedgeSecond x₀ y₀ z) := by
        simp [H, ha, FY]
      rw [hvalue]
      calc
        (T (suspensionTime z) * eY.hom (suspensionWedgeSecond x₀ y₀ z)) *
            (T (suspensionTime z) * eY.hom (suspensionWedgeSecond x₀ y₀ z))ᴴ =
          T (suspensionTime z) *
            (eY.hom (suspensionWedgeSecond x₀ y₀ z) *
              (eY.hom (suspensionWedgeSecond x₀ y₀ z))ᴴ) *
                (T (suspensionTime z))ᴴ := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
        _ = T (suspensionTime z) * (T (suspensionTime z))ᴴ := by
          rw [eY.mul_adjoint, fullFamily_apply, Matrix.mul_one]
        _ = 1 := hTright (suspensionTime z)
        _ = fullFamily (Suspension (Space x₀ y₀)) n z :=
          (fullFamily_apply _ _ _).symm

/-- A K₀ class on the suspended fat wedge that vanishes on both axes
vanishes globally. The proof uses full complement stabilization and the
checked gluing of stable trivializations. -/
theorem zero_of_suspended_axis_zero [T2Space X] [T2Space Y]
    (x₀ : X) (y₀ : Y) (c : KZeroSpace (Suspension (Space x₀ y₀)))
    (hX : KZeroSpace.map (suspensionFirstAxis x₀ y₀) c = 0)
    (hY : KZeroSpace.map (suspensionSecondAxis x₀ y₀) c = 0) : c = 0 := by
  obtain ⟨m, n, p, q, hc⟩ := exists_projection_diff c
  have hXclass : KZeroSpace.map (suspensionFirstAxis x₀ y₀) p.toKZero =
      KZeroSpace.map (suspensionFirstAxis x₀ y₀) q.toKZero := by
    rw [hc, map_sub] at hX
    exact sub_eq_zero.mp hX
  have hYclass : KZeroSpace.map (suspensionSecondAxis x₀ y₀) p.toKZero =
      KZeroSpace.map (suspensionSecondAxis x₀ y₀) q.toKZero := by
    rw [hc, map_sub] at hY
    exact sub_eq_zero.mp hY
  let P : ProjectionFamily (Suspension (Space x₀ y₀)) (Fin (m + n)) :=
    p.blockDirectSum q.complement
  have hPfullX : (P.pullback (suspensionFirstAxis x₀ y₀)).toKZero =
      (fullFamily (Suspension X) n).toKZero := by
    calc
      _ = KZeroSpace.map (suspensionFirstAxis x₀ y₀) P.toKZero :=
        ProjectionFamily.toKZero_pullback (suspensionFirstAxis x₀ y₀) P
      _ = KZeroSpace.map (suspensionFirstAxis x₀ y₀) p.toKZero +
          KZeroSpace.map (suspensionFirstAxis x₀ y₀) q.complement.toKZero := by
            rw [show P.toKZero = p.toKZero + q.complement.toKZero from
              ProjectionFamily.toKZero_blockDirectSum p q.complement, map_add]
      _ = KZeroSpace.map (suspensionFirstAxis x₀ y₀) q.toKZero +
          KZeroSpace.map (suspensionFirstAxis x₀ y₀) q.complement.toKZero := by rw [hXclass]
      _ = KZeroSpace.map (suspensionFirstAxis x₀ y₀)
          (q.toKZero + q.complement.toKZero) := by rw [map_add]
      _ = KZeroSpace.map (suspensionFirstAxis x₀ y₀) (fullFamily (Suspension (Space x₀ y₀)) n).toKZero :=
        congrArg (KZeroSpace.map (suspensionFirstAxis x₀ y₀))
          (ProjectionFamily.toKZero_add_complement_eq_full q)
      _ = (fullFamily (Suspension X) n).toKZero := by
        rw [← ProjectionFamily.toKZero_pullback,
          fullFamily_pullback]
  have hPfullY : (P.pullback (suspensionSecondAxis x₀ y₀)).toKZero =
      (fullFamily (Suspension Y) n).toKZero := by
    calc
      _ = KZeroSpace.map (suspensionSecondAxis x₀ y₀) P.toKZero :=
        ProjectionFamily.toKZero_pullback (suspensionSecondAxis x₀ y₀) P
      _ = KZeroSpace.map (suspensionSecondAxis x₀ y₀) p.toKZero +
          KZeroSpace.map (suspensionSecondAxis x₀ y₀) q.complement.toKZero := by
            rw [show P.toKZero = p.toKZero + q.complement.toKZero from
              ProjectionFamily.toKZero_blockDirectSum p q.complement, map_add]
      _ = KZeroSpace.map (suspensionSecondAxis x₀ y₀) q.toKZero +
          KZeroSpace.map (suspensionSecondAxis x₀ y₀) q.complement.toKZero := by rw [hYclass]
      _ = KZeroSpace.map (suspensionSecondAxis x₀ y₀)
          (q.toKZero + q.complement.toKZero) := by rw [map_add]
      _ = KZeroSpace.map (suspensionSecondAxis x₀ y₀) (fullFamily (Suspension (Space x₀ y₀)) n).toKZero :=
        congrArg (KZeroSpace.map (suspensionSecondAxis x₀ y₀))
          (ProjectionFamily.toKZero_add_complement_eq_full q)
      _ = (fullFamily (Suspension Y) n).toKZero := by
        rw [← ProjectionFamily.toKZero_pullback,
          fullFamily_pullback]
  obtain ⟨kX, ⟨eX⟩⟩ :=
    stableProjectionIso_of_toKZero_eq
      (P.pullback (suspensionFirstAxis x₀ y₀)) (fullFamily (Suspension X) n) hPfullX
  obtain ⟨kY, ⟨eY⟩⟩ :=
    stableProjectionIso_of_toKZero_eq
      (P.pullback (suspensionSecondAxis x₀ y₀)) (fullFamily (Suspension Y) n) hPfullY
  let k := kX + kY
  obtain ⟨eXk⟩ := StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionIso.addFull eX kY
  obtain ⟨eYk⟩ := StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionIso.addFull eY kX
  have eYk' : ProjectionIso
      ((P.pullback (suspensionSecondAxis x₀ y₀)).blockDirectSum (fullFamily (Suspension Y) k))
      ((fullFamily (Suspension Y) n).blockDirectSum (fullFamily (Suspension Y) k)) := by
    have hk : kY + kX = k := by dsimp [k]; omega
    rw [← hk]
    exact eYk
  let R : ProjectionFamily (Suspension (Space x₀ y₀)) (Fin (m + n + k)) :=
    P.blockDirectSum (fullFamily (Suspension (Space x₀ y₀)) k)
  have hRX : R.pullback (suspensionFirstAxis x₀ y₀) =
      (P.pullback (suspensionFirstAxis x₀ y₀)).blockDirectSum (fullFamily (Suspension X) k) := by
    change (P.blockDirectSum (fullFamily (Suspension (Space x₀ y₀)) k)).pullback
      (suspensionFirstAxis x₀ y₀) = _
    rw [ProjectionFamily.pullback_blockDirectSum, fullFamily_pullback]
  have hRY : R.pullback (suspensionSecondAxis x₀ y₀) =
      (P.pullback (suspensionSecondAxis x₀ y₀)).blockDirectSum (fullFamily (Suspension Y) k) := by
    change (P.blockDirectSum (fullFamily (Suspension (Space x₀ y₀)) k)).pullback
      (suspensionSecondAxis x₀ y₀) = _
    rw [ProjectionFamily.pullback_blockDirectSum, fullFamily_pullback]
  have eXr : ProjectionIso (R.pullback (suspensionFirstAxis x₀ y₀))
      (fullFamily (Suspension X) (n + k)) := by
    simpa only [hRX, fullFamily_blockDirectSum, k] using eXk
  have eYr : ProjectionIso (R.pullback (suspensionSecondAxis x₀ y₀))
      (fullFamily (Suspension Y) (n + k)) := by
    simpa only [hRY, fullFamily_blockDirectSum] using eYk'
  let eGlobal := glueSuspendedTrivialIso x₀ y₀ R eXr eYr
  have hRfull : R.toKZero = (fullFamily (Suspension (Space x₀ y₀)) (n + k)).toKZero :=
    eGlobal.toKZero_eq
  have hRdecomp : R.toKZero =
      p.toKZero + q.complement.toKZero +
        (fullFamily (Suspension (Space x₀ y₀)) k).toKZero := by
    calc
      R.toKZero = P.toKZero + (fullFamily (Suspension (Space x₀ y₀)) k).toKZero :=
        ProjectionFamily.toKZero_blockDirectSum P (fullFamily (Suspension (Space x₀ y₀)) k)
      _ = _ := by rw [ProjectionFamily.toKZero_blockDirectSum p q.complement]
  have hFullAdd : (fullFamily (Suspension (Space x₀ y₀)) (n + k)).toKZero =
      (fullFamily (Suspension (Space x₀ y₀)) n).toKZero +
        (fullFamily (Suspension (Space x₀ y₀)) k).toKZero := by
    simpa only [fullFamily_blockDirectSum] using
      (ProjectionFamily.toKZero_blockDirectSum
        (fullFamily (Suspension (Space x₀ y₀)) n) (fullFamily (Suspension (Space x₀ y₀)) k))
  have hEq : p.toKZero + q.complement.toKZero +
        (fullFamily (Suspension (Space x₀ y₀)) k).toKZero =
      q.toKZero + q.complement.toKZero +
        (fullFamily (Suspension (Space x₀ y₀)) k).toKZero := by
    calc
      _ = R.toKZero := hRdecomp.symm
      _ = (fullFamily (Suspension (Space x₀ y₀)) (n + k)).toKZero := hRfull
      _ = _ := by rw [hFullAdd, ← ProjectionFamily.toKZero_add_complement_eq_full q]
  have hpq : p.toKZero = q.toKZero :=
    add_right_cancel (add_right_cancel hEq)
  rw [hc, hpq, sub_self]

/-- The two axis restrictions jointly detect every genuine
projection-cycle K₀ class on the suspended fat wedge. -/
theorem suspendedAxisRestrictionInjective [T2Space X] [T2Space Y]
    (x₀ : X) (y₀ : Y) : Function.Injective (fun c : KZeroSpace (Suspension (Space x₀ y₀)) =>
      (KZeroSpace.map (suspensionFirstAxis x₀ y₀) c,
        KZeroSpace.map (suspensionSecondAxis x₀ y₀) c)) := by
  intro c d h
  have hX : KZeroSpace.map (suspensionFirstAxis x₀ y₀) (c - d) = 0 := by
    have hEq : KZeroSpace.map (suspensionFirstAxis x₀ y₀) c =
        KZeroSpace.map (suspensionFirstAxis x₀ y₀) d := congrArg Prod.fst h
    rw [map_sub, hEq, sub_self]
  have hY : KZeroSpace.map (suspensionSecondAxis x₀ y₀) (c - d) = 0 := by
    have hEq : KZeroSpace.map (suspensionSecondAxis x₀ y₀) c =
        KZeroSpace.map (suspensionSecondAxis x₀ y₀) d := congrArg Prod.snd h
    rw [map_sub, hEq, sub_self]
  exact sub_eq_zero.mp (zero_of_suspended_axis_zero x₀ y₀ (c - d) hX hY)


end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
