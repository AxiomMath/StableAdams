module

public import StableAdams.AlgebraicTopology.KTheory.Wedge.ExternalProduct
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionRepresentative
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableOfKZeroEq
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StablePadding
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open Matrix
open scoped Matrix

/-- Two rectangular partial isometries onto the same full finite-dimensional
target differ by a constant unitary on that target. -/
private theorem fullTargetCorrection {m n : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ)
    (U V : Matrix (Fin n) (Fin m) ℂ)
    (hUP : Uᴴ * U = P) (hVP : Vᴴ * V = P)
    (hUfull : U * Uᴴ = 1) (hVfull : V * Vᴴ = 1) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ,
      Tᴴ * T = 1 ∧ T * Tᴴ = 1 ∧ T * V = U := by
  have hUright : U * P = U := by
    calc
      U * P = U * (Uᴴ * U) := by rw [hUP]
      _ = (U * Uᴴ) * U := by rw [Matrix.mul_assoc]
      _ = U := by rw [hUfull, Matrix.one_mul]
  have hVright : V * P = V := by
    calc
      V * P = V * (Vᴴ * V) := by rw [hVP]
      _ = (V * Vᴴ) * V := by rw [Matrix.mul_assoc]
      _ = V := by rw [hVfull, Matrix.one_mul]
  refine ⟨U * Vᴴ, ?_, ?_, ?_⟩
  · calc
      (U * Vᴴ)ᴴ * (U * Vᴴ) = V * (Uᴴ * U) * Vᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = V * P * Vᴴ := by rw [hUP]
      _ = V * Vᴴ := by rw [hVright]
      _ = 1 := hVfull
  · calc
      (U * Vᴴ) * (U * Vᴴ)ᴴ = U * (Vᴴ * V) * Uᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hVP]
      _ = U * Uᴴ := by rw [hUright]
      _ = 1 := hUfull
  · calc
      (U * Vᴴ) * V = U * (Vᴴ * V) := by rw [Matrix.mul_assoc]
      _ = U * P := by rw [hVP]
      _ = U := hUright

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

@[simp] theorem firstAxis_basepoint (x₀ : X) (y₀ : Y) :
    firstAxis x₀ y₀ x₀ = wedgePoint x₀ y₀ := by
  apply Subtype.ext
  rfl

@[simp] theorem secondAxis_basepoint (x₀ : X) (y₀ : Y) :
    secondAxis x₀ y₀ y₀ = wedgePoint x₀ y₀ := by
  apply Subtype.ext
  rfl

/-- The arm on which the second coordinate is the selected basepoint. -/
def FirstArm (x₀ : X) (y₀ : Y) : Set (Space x₀ y₀) :=
  {w | w.1.2 = y₀}

/-- The arm on which the first coordinate is the selected basepoint. -/
def SecondArm (x₀ : X) (y₀ : Y) : Set (Space x₀ y₀) :=
  {w | w.1.1 = x₀}

theorem isClosed_firstArm [T2Space Y] (x₀ : X) (y₀ : Y) :
    IsClosed (FirstArm x₀ y₀) := by
  change IsClosed ((wedgeSecond x₀ y₀) ⁻¹' ({y₀} : Set Y))
  exact isClosed_singleton.preimage (wedgeSecond x₀ y₀).continuous

theorem isClosed_secondArm [T2Space X] (x₀ : X) (y₀ : Y) :
    IsClosed (SecondArm x₀ y₀) := by
  change IsClosed ((wedgeFirst x₀ y₀) ⁻¹' ({x₀} : Set X))
  exact isClosed_singleton.preimage (wedgeFirst x₀ y₀).continuous

theorem arms_cover (x₀ : X) (y₀ : Y) :
    FirstArm x₀ y₀ ∪ SecondArm x₀ y₀ = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro w
  rcases w.2 with hfirst | hsecond
  · exact Or.inr hfirst
  · exact Or.inl hsecond

theorem arms_intersection_point (x₀ : X) (y₀ : Y)
    (w : Space x₀ y₀) (hfirst : w ∈ FirstArm x₀ y₀)
    (hsecond : w ∈ SecondArm x₀ y₀) :
    w = wedgePoint x₀ y₀ := by
  apply Subtype.ext
  exact Prod.ext hsecond hfirst

/-- Stable trivializations on both closed arms glue after a constant
unitary correction in their common full target fiber. -/
private noncomputable def glueTrivialIso [T2Space X] [T2Space Y]
    (x₀ : X) (y₀ : Y) {m n : ℕ}
    (p : ProjectionFamily (Space x₀ y₀) (Fin m))
    (eX : ProjectionIso
      (ProjectionFamily.pullback (firstAxis x₀ y₀) p) (fullFamily X n))
    (eY : ProjectionIso
      (ProjectionFamily.pullback (secondAxis x₀ y₀) p) (fullFamily Y n)) :
    ProjectionIso p (fullFamily (Space x₀ y₀) n) := by
  classical
  let U : Matrix (Fin n) (Fin m) ℂ := eX.hom x₀
  let V : Matrix (Fin n) (Fin m) ℂ := eY.hom y₀
  have hUP : Uᴴ * U = p (wedgePoint x₀ y₀) := by
    simpa only [U, ProjectionFamily.pullback_apply, firstAxis_basepoint] using
      eX.adjoint_mul x₀
  have hVP : Vᴴ * V = p (wedgePoint x₀ y₀) := by
    simpa only [V, ProjectionFamily.pullback_apply, secondAxis_basepoint] using
      eY.adjoint_mul y₀
  have hUfull : U * Uᴴ = 1 := by
    simpa only [U, fullFamily_apply] using eX.mul_adjoint x₀
  have hVfull : V * Vᴴ = 1 := by
    simpa only [V, fullFamily_apply] using eY.mul_adjoint y₀
  let hCorr := fullTargetCorrection (p (wedgePoint x₀ y₀)) U V
    hUP hVP hUfull hVfull
  let T := Classical.choose hCorr
  have hTleft : Tᴴ * T = 1 := (Classical.choose_spec hCorr).1
  have hTright : T * Tᴴ = 1 := (Classical.choose_spec hCorr).2.1
  have hTmatch : T * V = U := (Classical.choose_spec hCorr).2.2
  let FX : Space x₀ y₀ → Matrix (Fin n) (Fin m) ℂ :=
    fun w => eX.hom (wedgeFirst x₀ y₀ w)
  let FY : Space x₀ y₀ → Matrix (Fin n) (Fin m) ℂ :=
    fun w => T * eY.hom (wedgeSecond x₀ y₀ w)
  have hFX : Continuous FX :=
    eX.continuous_hom.comp (wedgeFirst x₀ y₀).continuous
  have hFY : Continuous FY :=
    continuous_const.matrix_mul
      (eY.continuous_hom.comp (wedgeSecond x₀ y₀).continuous)
  have hmatch (w : Space x₀ y₀) (ha : w ∈ FirstArm x₀ y₀)
      (hb : w ∈ SecondArm x₀ y₀) : FX w = FY w := by
    have hw := arms_intersection_point x₀ y₀ w ha hb
    subst w
    change eX.hom x₀ = T * eY.hom y₀
    exact hTmatch.symm
  let H : Space x₀ y₀ → Matrix (Fin n) (Fin m) ℂ :=
    fun w => if w ∈ FirstArm x₀ y₀ then FX w else FY w
  have hHA : ContinuousOn H (FirstArm x₀ y₀) :=
    hFX.continuousOn.congr (by
      intro w hw
      simp [H, hw])
  have hHB : ContinuousOn H (SecondArm x₀ y₀) :=
    hFY.continuousOn.congr (by
      intro w hw
      by_cases ha : w ∈ FirstArm x₀ y₀
      · simp [H, ha, hmatch w ha hw]
      · simp [H, ha])
  have hH : Continuous H := by
    have hU := hHA.union_of_isClosed hHB
      (isClosed_firstArm x₀ y₀) (isClosed_secondArm x₀ y₀)
    rw [arms_cover] at hU
    exact continuousOn_univ.mp hU
  refine {
    hom := H
    continuous_hom := hH
    adjoint_mul := ?_
    mul_adjoint := ?_
  }
  · intro w
    by_cases ha : w ∈ FirstArm x₀ y₀
    · have hw : firstAxis x₀ y₀ w.1.1 = w := by
        apply Subtype.ext
        exact Prod.ext rfl ha.symm
      have hvalue : H w = eX.hom w.1.1 := by simp [H, ha, FX, wedgeFirst]
      rw [hvalue]
      simpa only [ProjectionFamily.pullback_apply, hw] using eX.adjoint_mul w.1.1
    · have hb : w ∈ SecondArm x₀ y₀ := by
        rcases w.2 with hleft | hright
        · exact hleft
        · exact False.elim (ha hright)
      have hw : secondAxis x₀ y₀ w.1.2 = w := by
        apply Subtype.ext
        exact Prod.ext hb.symm rfl
      have hvalue : H w = T * eY.hom w.1.2 := by simp [H, ha, FY, wedgeSecond]
      rw [hvalue]
      calc
        (T * eY.hom w.1.2)ᴴ * (T * eY.hom w.1.2) =
            (eY.hom w.1.2)ᴴ * (Tᴴ * T) * eY.hom w.1.2 := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
        _ = (eY.hom w.1.2)ᴴ * eY.hom w.1.2 := by
          rw [hTleft, Matrix.mul_one]
        _ = p w := by
          simpa only [ProjectionFamily.pullback_apply, hw] using eY.adjoint_mul w.1.2
  · intro w
    by_cases ha : w ∈ FirstArm x₀ y₀
    · have hvalue : H w = eX.hom w.1.1 := by simp [H, ha, FX, wedgeFirst]
      rw [hvalue, eX.mul_adjoint, fullFamily_apply, fullFamily_apply]
    · have hvalue : H w = T * eY.hom w.1.2 := by simp [H, ha, FY, wedgeSecond]
      rw [hvalue]
      calc
        (T * eY.hom w.1.2) * (T * eY.hom w.1.2)ᴴ =
            T * (eY.hom w.1.2 * (eY.hom w.1.2)ᴴ) * Tᴴ := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
        _ = T * Tᴴ := by rw [eY.mul_adjoint, fullFamily_apply, Matrix.mul_one]
        _ = 1 := hTright
        _ = fullFamily (Space x₀ y₀) n w := (fullFamily_apply _ _ _).symm

/-- A K₀ class on the literal fat wedge that vanishes on both axes
vanishes globally. The proof uses full complement stabilization and the
checked gluing of stable trivializations. -/
theorem zero_of_axis_zero [T2Space X] [T2Space Y]
    (x₀ : X) (y₀ : Y) (c : KZeroSpace (Space x₀ y₀))
    (hX : KZeroSpace.map (firstAxis x₀ y₀) c = 0)
    (hY : KZeroSpace.map (secondAxis x₀ y₀) c = 0) : c = 0 := by
  obtain ⟨m, n, p, q, hc⟩ := exists_projection_diff c
  have hXclass : KZeroSpace.map (firstAxis x₀ y₀) p.toKZero =
      KZeroSpace.map (firstAxis x₀ y₀) q.toKZero := by
    rw [hc, map_sub] at hX
    exact sub_eq_zero.mp hX
  have hYclass : KZeroSpace.map (secondAxis x₀ y₀) p.toKZero =
      KZeroSpace.map (secondAxis x₀ y₀) q.toKZero := by
    rw [hc, map_sub] at hY
    exact sub_eq_zero.mp hY
  let P : ProjectionFamily (Space x₀ y₀) (Fin (m + n)) :=
    p.blockDirectSum q.complement
  have hPfullX : (P.pullback (firstAxis x₀ y₀)).toKZero =
      (fullFamily X n).toKZero := by
    calc
      _ = KZeroSpace.map (firstAxis x₀ y₀) P.toKZero :=
        ProjectionFamily.toKZero_pullback (firstAxis x₀ y₀) P
      _ = KZeroSpace.map (firstAxis x₀ y₀) p.toKZero +
          KZeroSpace.map (firstAxis x₀ y₀) q.complement.toKZero := by
            rw [show P.toKZero = p.toKZero + q.complement.toKZero from
              ProjectionFamily.toKZero_blockDirectSum p q.complement, map_add]
      _ = KZeroSpace.map (firstAxis x₀ y₀) q.toKZero +
          KZeroSpace.map (firstAxis x₀ y₀) q.complement.toKZero := by rw [hXclass]
      _ = KZeroSpace.map (firstAxis x₀ y₀)
          (q.toKZero + q.complement.toKZero) := by rw [map_add]
      _ = KZeroSpace.map (firstAxis x₀ y₀) (fullFamily (Space x₀ y₀) n).toKZero :=
        congrArg (KZeroSpace.map (firstAxis x₀ y₀))
          (ProjectionFamily.toKZero_add_complement_eq_full q)
      _ = (fullFamily X n).toKZero := by
        rw [← ProjectionFamily.toKZero_pullback,
          fullFamily_pullback]
  have hPfullY : (P.pullback (secondAxis x₀ y₀)).toKZero =
      (fullFamily Y n).toKZero := by
    calc
      _ = KZeroSpace.map (secondAxis x₀ y₀) P.toKZero :=
        ProjectionFamily.toKZero_pullback (secondAxis x₀ y₀) P
      _ = KZeroSpace.map (secondAxis x₀ y₀) p.toKZero +
          KZeroSpace.map (secondAxis x₀ y₀) q.complement.toKZero := by
            rw [show P.toKZero = p.toKZero + q.complement.toKZero from
              ProjectionFamily.toKZero_blockDirectSum p q.complement, map_add]
      _ = KZeroSpace.map (secondAxis x₀ y₀) q.toKZero +
          KZeroSpace.map (secondAxis x₀ y₀) q.complement.toKZero := by rw [hYclass]
      _ = KZeroSpace.map (secondAxis x₀ y₀)
          (q.toKZero + q.complement.toKZero) := by rw [map_add]
      _ = KZeroSpace.map (secondAxis x₀ y₀) (fullFamily (Space x₀ y₀) n).toKZero :=
        congrArg (KZeroSpace.map (secondAxis x₀ y₀))
          (ProjectionFamily.toKZero_add_complement_eq_full q)
      _ = (fullFamily Y n).toKZero := by
        rw [← ProjectionFamily.toKZero_pullback,
          fullFamily_pullback]
  obtain ⟨kX, ⟨eX⟩⟩ :=
    stableProjectionIso_of_toKZero_eq
      (P.pullback (firstAxis x₀ y₀)) (fullFamily X n) hPfullX
  obtain ⟨kY, ⟨eY⟩⟩ :=
    stableProjectionIso_of_toKZero_eq
      (P.pullback (secondAxis x₀ y₀)) (fullFamily Y n) hPfullY
  let k := kX + kY
  obtain ⟨eXk⟩ := StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionIso.addFull eX kY
  obtain ⟨eYk⟩ := StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionIso.addFull eY kX
  have eYk' : ProjectionIso
      ((P.pullback (secondAxis x₀ y₀)).blockDirectSum (fullFamily Y k))
      ((fullFamily Y n).blockDirectSum (fullFamily Y k)) := by
    have hk : kY + kX = k := by dsimp [k]; omega
    rw [← hk]
    exact eYk
  let R : ProjectionFamily (Space x₀ y₀) (Fin (m + n + k)) :=
    P.blockDirectSum (fullFamily (Space x₀ y₀) k)
  have hRX : R.pullback (firstAxis x₀ y₀) =
      (P.pullback (firstAxis x₀ y₀)).blockDirectSum (fullFamily X k) := by
    change (P.blockDirectSum (fullFamily (Space x₀ y₀) k)).pullback
      (firstAxis x₀ y₀) = _
    rw [ProjectionFamily.pullback_blockDirectSum, fullFamily_pullback]
  have hRY : R.pullback (secondAxis x₀ y₀) =
      (P.pullback (secondAxis x₀ y₀)).blockDirectSum (fullFamily Y k) := by
    change (P.blockDirectSum (fullFamily (Space x₀ y₀) k)).pullback
      (secondAxis x₀ y₀) = _
    rw [ProjectionFamily.pullback_blockDirectSum, fullFamily_pullback]
  have eXr : ProjectionIso (R.pullback (firstAxis x₀ y₀))
      (fullFamily X (n + k)) := by
    simpa only [hRX, fullFamily_blockDirectSum, k] using eXk
  have eYr : ProjectionIso (R.pullback (secondAxis x₀ y₀))
      (fullFamily Y (n + k)) := by
    simpa only [hRY, fullFamily_blockDirectSum] using eYk'
  let eGlobal := glueTrivialIso x₀ y₀ R eXr eYr
  have hRfull : R.toKZero = (fullFamily (Space x₀ y₀) (n + k)).toKZero :=
    eGlobal.toKZero_eq
  have hRdecomp : R.toKZero =
      p.toKZero + q.complement.toKZero +
        (fullFamily (Space x₀ y₀) k).toKZero := by
    calc
      R.toKZero = P.toKZero + (fullFamily (Space x₀ y₀) k).toKZero :=
        ProjectionFamily.toKZero_blockDirectSum P (fullFamily (Space x₀ y₀) k)
      _ = _ := by rw [ProjectionFamily.toKZero_blockDirectSum p q.complement]
  have hFullAdd : (fullFamily (Space x₀ y₀) (n + k)).toKZero =
      (fullFamily (Space x₀ y₀) n).toKZero +
        (fullFamily (Space x₀ y₀) k).toKZero := by
    simpa only [fullFamily_blockDirectSum] using
      (ProjectionFamily.toKZero_blockDirectSum
        (fullFamily (Space x₀ y₀) n) (fullFamily (Space x₀ y₀) k))
  have hEq : p.toKZero + q.complement.toKZero +
        (fullFamily (Space x₀ y₀) k).toKZero =
      q.toKZero + q.complement.toKZero +
        (fullFamily (Space x₀ y₀) k).toKZero := by
    calc
      _ = R.toKZero := hRdecomp.symm
      _ = (fullFamily (Space x₀ y₀) (n + k)).toKZero := hRfull
      _ = _ := by rw [hFullAdd, ← ProjectionFamily.toKZero_add_complement_eq_full q]
  have hpq : p.toKZero = q.toKZero :=
    add_right_cancel (add_right_cancel hEq)
  rw [hc, hpq, sub_self]

/-- The two axis restrictions jointly detect every genuine
projection-cycle K₀ class on the compact Hausdorff fat wedge. -/
theorem axisRestrictionInjective [T2Space X] [T2Space Y]
    (x₀ : X) (y₀ : Y) : AxisRestrictionInjective x₀ y₀ := by
  intro c d h
  have hX : KZeroSpace.map (firstAxis x₀ y₀) (c - d) = 0 := by
    have hEq : KZeroSpace.map (firstAxis x₀ y₀) c =
        KZeroSpace.map (firstAxis x₀ y₀) d := congrArg Prod.fst h
    rw [map_sub, hEq, sub_self]
  have hY : KZeroSpace.map (secondAxis x₀ y₀) (c - d) = 0 := by
    have hEq : KZeroSpace.map (secondAxis x₀ y₀) c =
        KZeroSpace.map (secondAxis x₀ y₀) d := congrArg Prod.snd h
    rw [map_sub, hEq, sub_self]
  exact sub_eq_zero.mp (zero_of_axis_zero x₀ y₀ (c - d) hX hY)

/-- Genuine cofiber exactness lifts the external product on pointed compact
Hausdorff spaces through the cone of the actual fat-wedge inclusion. -/
theorem externalProduct_cone_lift
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (x₀ : X) (y₀ : Y)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    ∃ c : ReducedKZeroSpace
        (StableAdams.SphereKTheory.TopologicalMappingCone.Space (inclusion x₀ y₀))
        (StableAdams.SphereKTheory.TopologicalMappingCone.apex (inclusion x₀ y₀)),
      reducedRestriction (inclusion x₀ y₀) (wedgePoint x₀ y₀) c =
        externalReduced x₀ y₀ a b :=
  externalProduct_cone_lift_of_axis_injective x₀ y₀
    (axisRestrictionInjective x₀ y₀) a b

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
