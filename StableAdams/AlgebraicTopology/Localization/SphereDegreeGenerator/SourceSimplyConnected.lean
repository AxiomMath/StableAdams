module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.PointSet
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RelativeCW
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Connectivity
import TauCeti.AlgebraicTopology.Homotopy.CellAttachment

@[expose] public section

/-!
# The source of every generator is simply connected

The
source `(B ∧ ∂I^k₊) ⊔_{S^n ∧ ∂I^k₊} (S^n ∧ I^k₊)` of `j_{s,n,k}` is simply connected (`n ≥ 2`).

* `k = 0`: `∂I^0 = ∅`, and the source is homeomorphic to `S^n` (`jSourceZeroHomeo`);
* `k ≥ 1`: the target `B ∧ I^k₊` is simply connected, and `j_{s,n,k}` is a relative CW complex
  (`jRelCW`) whose cells have dimensions `n + k ≥ 3` and `n + k + 1`, so by Hatcher's
  Corollary 4.12 (Tau Ceti's `TopCat.RelativeCWComplex.bijective_homotopyGroupMap`) it is
  bijective on `π₁` at every basepoint.
-/

open CategoryTheory Topology Set StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### Simple connectivity from `π₁` -/

/-- A path-connected space with trivial cubical `π₁` at every point is simply connected. -/
theorem simplyConnectedSpace_of_subsingleton_pi1 {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (h : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x)) :
    SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  have := h x
  have : Subsingleton (FundamentalGroup X x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).symm.subsingleton
  exact (FundamentalGroupoid.fromPath_eq_iff_homotopic γ (Path.refl x)).1
    (congrArg CategoryTheory.End.asHom (Subsingleton.elim (α := FundamentalGroup X x)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)))))

theorem subsingleton_pi1_of_simplyConnected {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) : Subsingleton (HomotopyGroup (Fin 1) X x) := by
  have : Subsingleton (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x x))
  have : Subsingleton (FundamentalGroup X x) := CategoryTheory.End.homEquiv.subsingleton
  exact (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).subsingleton

/-! ### The first-coordinate collapse of a smash -/

section SmashFst

variable {A : Type} [TopologicalSpace A] (a₀ : A) {T : Type} [TopologicalSpace T]

/-- The collapse `A ∧ T₊ → A`, `[a, t] ↦ a`, `[a, +] ↦ a₀`. -/
def smashFst : C(Smash.{u} (T := T) a₀, A) where
  toFun := Quot.lift (fun p => Sum.elim (fun _ => (WithGeneratedByTopology.equiv p).1)
      (fun _ => a₀) (WithGeneratedByTopology.equiv p).2) (by
    have hw : ∀ p ∈ wedge.{u} (T := T) a₀,
        Sum.elim (fun _ => (WithGeneratedByTopology.equiv p).1)
          (fun _ => a₀) (WithGeneratedByTopology.equiv p).2 = a₀ := by
      intro p hp
      rcases hp with hp | hp
      · rcases h : (WithGeneratedByTopology.equiv p).2 with t | t
        · simp only [Sum.elim_inl]; exact hp
        · rfl
      · rw [hp]; rfl
    rintro p q ⟨hp, hq⟩
    exact (hw p hp).trans (hw q hq).symm)
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    have : (fun p : kProd.{u} A (Plus T) =>
        Sum.elim (fun _ => (WithGeneratedByTopology.equiv p).1)
          (fun _ => a₀) (WithGeneratedByTopology.equiv p).2) =
        (Sum.elim (fun q : A × T => q.1) (fun _ : A × PUnit.{1} => a₀) ∘
          Homeomorph.prodSumDistrib) ∘ WithGeneratedByTopology.equiv := by
      funext p
      simp only [Function.comp_apply]
      rcases (WithGeneratedByTopology.equiv p) with ⟨b, t | t⟩ <;> rfl
    rw [this]
    exact ((continuous_fst.sumElim continuous_const).comp
      (Homeomorph.prodSumDistrib).continuous).comp WithGeneratedByTopology.continuous_equiv

theorem smashFst_smk (a : A) (t : T) : smashFst.{u} a₀ (smk.{u} a₀ a t) = a := rfl

theorem smashFst_base : smashFst.{u} (T := T) a₀ (smashBase a₀) = a₀ := rfl

end SmashFst

/-! ### `k = 0`: the source is `S^n` -/

section Zero

variable (s : ℤ) (n : ℕ) [NeZero n]

/-- The unique point of `I^0`. -/
def cube0 : Cube 0 := fun i => i.elim0

theorem eq_cube0 (t : Cube 0) : t = cube0 := funext fun i => i.elim0

/-- `S^n → A_{s,n,0}`, `x ↦ [x, *]`. -/
def fromSphere0 : C(CubeSphere n, SphereDegree.jSource.{u} s n 0) :=
  ⟨fun x => srcR.{u} s n 0 x cube0, (ppInr.{u} (sphereBase n) (SphereDegree.bBase s n)
    (SphereDegree.i s n) (SphereDegree.i_base s n) (bdIncl 0)).continuous.comp
      ((continuous_smk.{u} (sphereBase n)).comp (continuous_id.prodMk continuous_const))⟩

/-- `A_{s,n,0} → S^n`, collapsing the (one-point) `B ∧ ∂I^0₊` part. -/
def toSphere0 : C(SphereDegree.jSource.{u} s n 0, CubeSphere n) :=
  ppDesc.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
    (SphereDegree.i_base s n) (bdIncl 0) (ContinuousMap.const _ (sphereBase n))
    (smashFst.{u} (sphereBase n)) fun w => by
      rcases smash_cases.{u} _ w with rfl | ⟨x, t, rfl⟩
      · rw [smashMap_base]
        rfl
      · exact isEmptyElim t

theorem toSphere0_srcR (x : CubeSphere n) (t : Cube 0) :
    toSphere0.{u} s n (srcR.{u} s n 0 x t) = x := rfl

/-- **For `k = 0` the source of `j_{s,n,0}` is `S^n`.** -/
def jSourceZeroHomeo : SphereDegree.jSource.{u} s n 0 ≃ₜ CubeSphere n where
  toFun := toSphere0.{u} s n
  invFun := fromSphere0.{u} s n
  left_inv q := by
    rcases jSource_cases.{u} s n 0 q with rfl | ⟨b, t, -, rfl⟩ | ⟨x, t, -, rfl⟩
    · change srcR.{u} s n 0 (toSphere0.{u} s n (SphereDegree.jSourceBase.{u} s n 0)) cube0 = _
      exact srcR_base.{u} s n 0 _
    · exact isEmptyElim t
    · change srcR.{u} s n 0 x cube0 = _
      rw [eq_cube0 t]
  right_inv x := rfl
  continuous_toFun := (toSphere0.{u} s n).continuous
  continuous_invFun := (fromSphere0.{u} s n).continuous

end Zero

/-! ### The source is simply connected -/

section Source

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

instance t2Space_ofJSource : T2Space (TopCat.of (SphereDegree.jSource.{u} s n k)) :=
  t2Space_jSource.{u} s n k

/-- **The source of `j_{s,n,k}` is simply connected** for `n ≥ 2`. -/
theorem simplyConnectedSpace_jSource (hn : 2 ≤ n) :
    SimplyConnectedSpace (SphereDegree.jSource.{u} s n k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := simplyConnectedSpace_cubeSphere n hn
    exact (jSourceZeroHomeo.{u} s n).toHomotopyEquiv.simplyConnectedSpace
  · refine simplyConnectedSpace_of_subsingleton_pi1 fun a => ?_
    have := simplyConnectedSpace_jTarget.{u} s n k hn
    have hbij := (jRelCW.{u} s n k).bijective_homotopyGroupMap (N := Fin 1) (n := 2)
      (fun m hm => isEmpty_jRelCW_attachCells.{u} s n k (by omega) (by omega) _) (by simp) a
    have : Subsingleton (HomotopyGroup (Fin 1) (SphereDegree.jTarget.{u} s n k)
        (SphereDegree.jMap.{u} s n k a)) := subsingleton_pi1_of_simplyConnected _
    exact hbij.injective.subsingleton

end Source

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
