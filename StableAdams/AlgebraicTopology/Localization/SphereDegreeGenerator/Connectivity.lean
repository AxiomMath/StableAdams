module

public import StableAdams.Topology.CWComplex.Attachment.HighCellConnectivity
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RestrictionWeakEquivalence
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.ExtensionAdjunction

@[expose] public section

/-!
# Connectivity of the generators' sources and targets

Connectivity and simple connectivity of the source and target of the generators
(the parts proved here).

* `cubeSphereHomeomorphDiskAttach`: `S^n = I^n/∂I^n` is homeomorphic to the attachment of one
  `n`-disk to a point (`CWHEP.DiskAttach`), hence `simplyConnectedSpace_cubeSphere` (`n ≥ 2`) by
  `CWHEP.simplyConnectedSpace_diskAttach`;
* `bHomotopyEquiv`: `B_{s,n} ≃ S^n` (cylinder projection / top inclusion);
* `jTargetHomotopyEquiv`: `B_{s,n} ∧ I^k₊ ≃ B_{s,n}` (contract the cube);
* `simplyConnectedSpace_jTarget`, `pathConnectedSpace_jTarget`, `pathConnectedSpace_jSource`.
-/

open Topology Set Metric unitInterval StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### The cubical sphere is a one-cell disk attachment -/

section Disk

variable (n : ℕ)

/-- The affine identification `I^n → [-1, 1]^n`, `y ↦ 2y - 1`. -/
def toBall (y : Cube n) : Fin n → ℝ := fun i => 2 * (y i : ℝ) - 1

theorem continuous_toBall : Continuous (toBall n) :=
  continuous_pi fun i => (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
    continuous_const

theorem abs_toBall_le (y : Cube n) (i : Fin n) : |toBall n y i| ≤ 1 := by
  have h0 := (y i).2.1
  have h1 := (y i).2.2
  rw [abs_le]
  constructor <;> simp only [toBall] <;> linarith

theorem norm_toBall_le (y : Cube n) : ‖toBall n y‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_toBall_le n y i

theorem norm_toBall_eq_one {y : Cube n} (hy : y ∈ cubeBoundary n) : ‖toBall n y‖ = 1 := by
  obtain ⟨i, hi⟩ := hy
  refine le_antisymm (norm_toBall_le n y) ?_
  have : |toBall n y i| = 1 := by
    rcases hi with h | h <;> norm_num [toBall, h]
  calc (1 : ℝ) = ‖toBall n y i‖ := by rw [Real.norm_eq_abs, this]
    _ ≤ ‖toBall n y‖ := norm_le_pi_norm _ i

theorem norm_toBall_lt_one {y : Cube n} (hy : y ∉ cubeBoundary n) : ‖toBall n y‖ < 1 := by
  refine (pi_norm_lt_iff zero_lt_one).2 fun i => ?_
  have h0 : y i ≠ 0 := fun h => hy ⟨i, Or.inl h⟩
  have h1 : y i ≠ 1 := fun h => hy ⟨i, Or.inr h⟩
  have h0' : (0 : ℝ) < y i := lt_of_le_of_ne (y i).2.1 fun h => h0 (Subtype.ext h.symm)
  have h1' : (y i : ℝ) < 1 := lt_of_le_of_ne (y i).2.2 fun h => h1 (Subtype.ext h)
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> simp only [toBall] <;> linarith

theorem toBall_injective : Function.Injective (toBall n) := by
  intro y y' h
  funext i
  have := congrFun h i
  simp only [toBall] at this
  exact Subtype.ext (by linarith)

variable [NeZero n]

/-- The one-disk attachment to a point. -/
abbrev SphereDisk : Type :=
  DiskAttach (ι := PUnit.{1}) (fun _ => n) (X := PUnit.{1}) fun _ => ContinuousMap.const _ PUnit.unit

/-- The ball point of `y ∈ I^n`. -/
def ballPt (y : Cube n) : closedBall (0 : Fin n → ℝ) 1 :=
  ⟨toBall n y, mem_closedBall_zero_iff.2 (norm_toBall_le n y)⟩

/-- `S^n → D^n/∂D^n`, `[y] ↦ [2y - 1]`. -/
def sphereToDisk : C(CubeSphere n, SphereDisk n) where
  toFun := Quot.lift (fun y => diskCell (n := fun _ => n) (fun _ => ContinuousMap.const _ PUnit.unit)
      PUnit.unit (ballPt n y)) (by
    rintro y y' ⟨hy, hy'⟩
    rw [diskCell_of_norm_eq_one _ _ _ (norm_toBall_eq_one n hy),
      diskCell_of_norm_eq_one _ _ _ (norm_toBall_eq_one n hy')])
  continuous_toFun := continuous_quot_lift _ ((diskCell _ _).continuous.comp
    ((continuous_toBall n).subtype_mk _))

theorem sphereToDisk_bijective : Function.Bijective (sphereToDisk n) := by
  set a : ∀ _ : PUnit.{1}, C(sphere (0 : Fin n → ℝ) 1, PUnit.{1}) :=
    fun _ => ContinuousMap.const _ PUnit.unit
  constructor
  · intro p q hpq
    induction p using Quot.ind with | mk y => ?_
    induction q using Quot.ind with | mk y' => ?_
    change diskCell a PUnit.unit (ballPt n y) = diskCell a PUnit.unit (ballPt n y') at hpq
    by_cases hy : y ∈ cubeBoundary n
    · by_cases hy' : y' ∈ cubeBoundary n
      · exact Quot.sound ⟨hy, hy'⟩
      · exfalso
        rw [diskCell_of_norm_eq_one a PUnit.unit (ballPt n y) (norm_toBall_eq_one n hy)] at hpq
        obtain ⟨hs, -⟩ := (diskCell_eq_diskBase_iff a _ _ _).1 hpq.symm
        exact (norm_toBall_lt_one n hy').ne (mem_sphere_zero_iff_norm.1 hs)
    · have hinj := diskCell_inj a (b := ballPt n y) (norm_toBall_lt_one n hy) hpq
      have hb := eq_of_heq (Sigma.mk.inj hinj).2
      exact congrArg _ (toBall_injective n (congrArg Subtype.val hb))
  · intro p
    rcases disk_cases a p with ⟨x, rfl⟩ | ⟨i, b, -, rfl⟩
    · refine ⟨sphereMk n (cubeCorner n), ?_⟩
      change diskCell a PUnit.unit (ballPt n (cubeCorner n)) = _
      rw [diskCell_of_norm_eq_one a PUnit.unit (ballPt n (cubeCorner n))
        (norm_toBall_eq_one n (cubeCorner_mem n))]
    · let y : Cube n := fun j => ⟨((b : Fin n → ℝ) j + 1) / 2, by
        have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 b.2) j
        rw [Real.norm_eq_abs, abs_le] at this
        constructor <;> linarith [this.1, this.2]⟩
      refine ⟨sphereMk n y, ?_⟩
      change diskCell a PUnit.unit (ballPt n y) = _
      congr 1
      apply Subtype.ext
      funext j
      simp only [ballPt, toBall, y]
      ring

/-- **`S^n` is the one-cell disk attachment `D^n/∂D^n`.** -/
def cubeSphereHomeomorphDiskAttach : CubeSphere n ≃ₜ SphereDisk n :=
  have : T2Space (SphereDisk n) :=
    (diskAttach_props.{0, 0, 0} (ι := PUnit.{1}) (fun _ => n) (X := PUnit.{1})
      (fun _ => ContinuousMap.const _ PUnit.unit)).2.2.2.1 inferInstance
  (sphereToDisk n).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (sphereToDisk_bijective n))

/-- **`S^n` is simply connected for `n ≥ 2`.** -/
theorem simplyConnectedSpace_cubeSphere (hn : 2 ≤ n) : SimplyConnectedSpace (CubeSphere n) :=
  have : SimplyConnectedSpace (SphereDisk n) := simplyConnectedSpace_diskAttach _ fun _ => hn
  (cubeSphereHomeomorphDiskAttach n).toHomotopyEquiv.simplyConnectedSpace

end Disk

/-! ### `B_{s,n} ≃ S^n` -/

section Cylinder

variable (s : ℤ) (n : ℕ) [NeZero n]

/-- `B_{s,n}` is homotopy equivalent to `S^n` (cylinder projection, top inclusion). -/
def bHomotopyEquiv : ContinuousMap.HomotopyEquiv (SphereDegree.B s n) (CubeSphere n) where
  toFun := proj s n
  invFun := top s n
  left_inv := ⟨(cylDeformation _ _ _).symm⟩
  right_inv := by
    have : (proj s n).comp (top s n) = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
    rw [this]

/-- `B_{s,n}` is a `k`-space. -/
instance isGeneratedBy_B : IsGeneratedBy tests.{u} (SphereDegree.B s n) := by
  have : IsGeneratedBy tests.{u} (CubeSphere n × I) := isGeneratedBy_tests_of_compact.{u} _
  have : IsGeneratedBy tests.{u} (Wedge (sphereBase n) (sphereBase n)) :=
    inferInstanceAs (IsGeneratedBy tests.{u} (Quot (NDR.PushoutRel
      (wedgeMap (sphereBase n) (sphereBase n)))))
  exact inferInstanceAs (IsGeneratedBy tests.{u} (Quot (NDR.PushoutRel
    (attachMap (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n)
      (SphereDegree.isClosed_sphereBase n)))))

theorem joined_top_proj (b : SphereDegree.B s n) : Joined b (top s n (proj s n b)) :=
  ⟨homotopyTrack (cylDeformation _ _ _) b⟩

omit [NeZero n] in
instance pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  ⟨⟨0⟩, fun x y => ⟨⟨⟨fun t => ⟨(1 - (t : ℝ)) * x + t * y, by
      constructor
      · nlinarith [x.2.1, x.2.2, y.2.1, y.2.2, t.2.1, t.2.2]
      · nlinarith [x.2.1, x.2.2, y.2.1, y.2.2, t.2.1, t.2.2]⟩, by fun_prop⟩,
    by ext; simp, by ext; simp⟩⟩⟩

instance pathConnectedSpace_cubeSphere : PathConnectedSpace (CubeSphere n) :=
  Function.Surjective.pathConnectedSpace (f := sphereMk n) (fun p => Quot.exists_rep p)
    (sphereMk n).continuous

instance pathConnectedSpace_B : PathConnectedSpace (SphereDegree.B s n) := by
  refine ⟨⟨SphereDegree.bBase s n⟩, fun b b' => ?_⟩
  exact (joined_top_proj s n b).trans
    (((PathConnectedSpace.joined _ _).map (top s n).continuous).trans (joined_top_proj s n b').symm)

end Cylinder

/-! ### Smash with `T₊` for a path-connected `A` -/

section Smash

variable {A : Type} [TopologicalSpace A] (a₀ : A) {T : Type} [TopologicalSpace T]

theorem smash_mk_eq_base_of_mem {q : kProd.{u} A (Plus T)} (hq : q ∈ wedge a₀) :
    (Quot.mk _ q : Smash.{u} (T := T) a₀) = smashBase a₀ :=
  Quot.sound ⟨hq, Or.inr rfl⟩

/-- Every point of `A ∧ T₊` is joined to the basepoint when `A` is path connected. -/
theorem joined_smashBase [PathConnectedSpace A] (p : Smash.{u} (T := T) a₀) :
    Joined p (smashBase a₀) := by
  induction p using Quot.ind with | mk q => ?_
  obtain ⟨⟨a, c⟩, rfl⟩ := WithGeneratedByTopology.equiv.symm.surjective q
  rcases c with t | t
  · let γ := (PathConnectedSpace.joined a a₀).somePath
    have : IsGeneratedBy tests.{u} I := isGeneratedBy_tests_of_compact.{u} I
    let δ : C(I, Smash.{u} (T := T) a₀) :=
      ⟨fun τ => Quot.mk _ (WithGeneratedByTopology.equiv.symm (γ τ, Sum.inl t)),
        continuous_quot_mk.comp (continuous_symm_comp (γ.continuous.prodMk continuous_const))⟩
    refine ⟨⟨δ, ?_, ?_⟩⟩
    · change Quot.mk _ (WithGeneratedByTopology.equiv.symm (γ 0, Sum.inl t)) = _
      rw [γ.source]
    · change Quot.mk _ (WithGeneratedByTopology.equiv.symm (γ 1, Sum.inl t)) = _
      rw [γ.target]
      exact smash_mk_eq_base_of_mem a₀ (Or.inl rfl)
  · rw [smash_mk_eq_base_of_mem a₀ (Or.inr rfl)]

instance pathConnectedSpace_smash [PathConnectedSpace A] :
    PathConnectedSpace (Smash.{u} (T := T) a₀) :=
  ⟨⟨smashBase a₀⟩, fun p q => (joined_smashBase a₀ p).trans (joined_smashBase a₀ q).symm⟩

end Smash

/-! ### Sources and targets of the generators -/

section Generators

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

/-- The source `(B ∧ ∂I^k₊) ⊔_{S^n ∧ ∂I^k₊} (S^n ∧ I^k₊)` of `j_{s,n,k}` is path connected. -/
instance pathConnectedSpace_jSource : PathConnectedSpace (SphereDegree.jSource.{u} s n k) := by
  have hb : ∀ p : SphereDegree.jSource.{u} s n k,
      Joined p (SphereDegree.jSourceBase.{u} s n k) := by
    intro p
    induction p using Quot.ind with | mk p => ?_
    rcases p with x | y
    · exact (joined_smashBase (SphereDegree.bBase s n) x).map
        (ppInl.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
          (SphereDegree.i_base s n) (bdIncl k)).continuous
    · have := (joined_smashBase (sphereBase n) y).map
        (ppInr.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
          (SphereDegree.i_base s n) (bdIncl k)).continuous
      rwa [ppInr_base] at this
  exact ⟨⟨SphereDegree.jSourceBase.{u} s n k⟩, fun p q => (hb p).trans (hb q).symm⟩

/-- The target `B ∧ I^k₊` of `j_{s,n,k}` is path connected. -/
instance pathConnectedSpace_jTarget : PathConnectedSpace (SphereDegree.jTarget.{u} s n k) :=
  pathConnectedSpace_smash _

/-- The cube contraction `(τ, t) ↦ (1 - τ) t`. -/
def shrinkCube (τ : I) (t : Cube k) : Cube k := fun i => t i * σ τ

theorem continuous_shrinkCube : Continuous fun q : I × Cube k => shrinkCube k q.1 q.2 :=
  continuous_pi fun i => (continuous_apply i |>.comp continuous_snd).mul
    (unitInterval.continuous_symm.comp continuous_fst)

/-- The contraction on `I^k₊`. -/
def shrinkPlus : C(I × Plus (Cube k), Plus (Cube k)) :=
  ⟨fun q => Sum.map (shrinkCube k q.1) id q.2, by
    have : (fun q : I × Plus (Cube k) => Sum.map (shrinkCube k q.1) id q.2) =
        Sum.elim (fun q : I × Cube k => Sum.inl (shrinkCube k q.1 q.2))
          (fun q : I × PUnit.{1} => Sum.inr q.2) ∘ Homeomorph.prodSumDistrib := by
      funext ⟨τ, c⟩
      cases c <;> rfl
    rw [this]
    exact ((continuous_inl.comp (continuous_shrinkCube k)).sumElim
      (continuous_inr.comp continuous_snd)).comp (Homeomorph.prodSumDistrib).continuous⟩

/-- The collapse `B ∧ I^k₊ → B`, `[b, t] ↦ b`. -/
def smashColl : C(SphereDegree.jTarget.{u} s n k, SphereDegree.B s n) where
  toFun := Quot.lift (fun p => Sum.elim (fun _ => (WithGeneratedByTopology.equiv p).1)
      (fun _ => SphereDegree.bBase s n) (WithGeneratedByTopology.equiv p).2) (by
    have hw : ∀ p ∈ wedge.{u} (T := Cube k) (SphereDegree.bBase s n),
        Sum.elim (fun _ => (WithGeneratedByTopology.equiv p).1)
          (fun _ => SphereDegree.bBase s n) (WithGeneratedByTopology.equiv p).2 =
            SphereDegree.bBase s n := by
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
    have : (fun p : kProd.{u} (SphereDegree.B s n) (Plus (Cube k)) =>
        Sum.elim (fun _ => (WithGeneratedByTopology.equiv p).1)
          (fun _ => SphereDegree.bBase s n) (WithGeneratedByTopology.equiv p).2) =
        (Sum.elim (fun q : SphereDegree.B s n × Cube k => q.1)
          (fun _ : SphereDegree.B s n × PUnit.{1} => SphereDegree.bBase s n) ∘
          Homeomorph.prodSumDistrib) ∘ WithGeneratedByTopology.equiv := by
      funext p
      simp only [Function.comp_apply]
      rcases (WithGeneratedByTopology.equiv p) with ⟨b, t | t⟩ <;> rfl
    rw [this]
    exact ((continuous_fst.sumElim continuous_const).comp
      (Homeomorph.prodSumDistrib).continuous).comp WithGeneratedByTopology.continuous_equiv

/-- The inclusion `B → B ∧ I^k₊`, `b ↦ [b, 0]`. -/
def smashIncl : C(SphereDegree.B s n, SphereDegree.jTarget.{u} s n k) :=
  ⟨fun b => Quot.mk _ (WithGeneratedByTopology.equiv.symm (b, Sum.inl fun _ => 0)),
    continuous_quot_mk.comp (continuous_symm_comp (continuous_id.prodMk continuous_const))⟩

/-- The contraction homotopy `1 ≃ incl ∘ coll` on `B ∧ I^k₊`. -/
def smashContraction : ContinuousMap.Homotopy (ContinuousMap.id (SphereDegree.jTarget.{u} s n k))
    ((smashIncl.{u} s n k).comp (smashColl.{u} s n k)) where
  toFun q := Quot.lift (fun p => (Quot.mk _ (WithGeneratedByTopology.equiv.symm
      ((WithGeneratedByTopology.equiv p).1,
        shrinkPlus k (q.1, (WithGeneratedByTopology.equiv p).2))) :
          SphereDegree.jTarget.{u} s n k)) (by
    rintro p p' ⟨hp, hp'⟩
    apply Quot.sound
    refine ⟨?_, ?_⟩
    · rcases hp with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        change Sum.map _ id (WithGeneratedByTopology.equiv p).2 = _
        rw [h]; rfl
    · rcases hp' with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        change Sum.map _ id (WithGeneratedByTopology.equiv p').2 = _
        rw [h]; rfl) q.2
  continuous_toFun := by
    refine (isQuotientMap_quot_mk).continuous_lift_prod_right ?_
    have := isGeneratedBy_unitInterval_prod.{u} (kProd.{u} (SphereDegree.B s n) (Plus (Cube k)))
    refine continuous_quot_mk.comp (continuous_symm_comp ?_)
    have hc := WithGeneratedByTopology.continuous_equiv.comp
      (continuous_snd : Continuous fun q : I × kProd.{u} (SphereDegree.B s n) (Plus (Cube k)) => q.2)
    exact (continuous_fst.comp hc).prodMk
      ((shrinkPlus k).continuous.comp (continuous_fst.prodMk (continuous_snd.comp hc)))
  map_zero_left p := by
    induction p using Quot.ind with | mk p => ?_
    obtain ⟨⟨b, t⟩, rfl⟩ := WithGeneratedByTopology.equiv.symm.surjective p
    rcases t with t | t
    · have h0 : shrinkCube k 0 t = t := funext fun i => by simp [shrinkCube]
      change Quot.mk _ (WithGeneratedByTopology.equiv.symm (b, Sum.inl (shrinkCube k 0 t))) = _
      rw [h0]
      rfl
    · rfl
  map_one_left p := by
    induction p using Quot.ind with | mk p => ?_
    obtain ⟨⟨b, t⟩, rfl⟩ := WithGeneratedByTopology.equiv.symm.surjective p
    rcases t with t | t
    · change Quot.mk _ (WithGeneratedByTopology.equiv.symm (b, Sum.inl (shrinkCube k 1 t))) =
        Quot.mk _ (WithGeneratedByTopology.equiv.symm (b, Sum.inl fun _ => 0))
      have h1 : shrinkCube k 1 t = fun _ => 0 := funext fun i => by simp [shrinkCube]
      rw [h1]
    · exact Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

/-- **`B ∧ I^k₊ ≃ B`.** -/
def jTargetHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (SphereDegree.jTarget.{u} s n k) (SphereDegree.B s n) where
  toFun := smashColl.{u} s n k
  invFun := smashIncl.{u} s n k
  left_inv := ⟨(smashContraction.{u} s n k).symm⟩
  right_inv := by
    have : (smashColl.{u} s n k).comp (smashIncl.{u} s n k) = ContinuousMap.id _ :=
      ContinuousMap.ext fun _ => rfl
    rw [this]

/-- **The target of `j_{s,n,k}` is simply connected** (`n ≥ 2`): `B ∧ I^k₊ ≃ B ≃ S^n`. -/
theorem simplyConnectedSpace_jTarget (hn : 2 ≤ n) :
    SimplyConnectedSpace (SphereDegree.jTarget.{u} s n k) :=
  have := simplyConnectedSpace_cubeSphere n hn
  ((jTargetHomotopyEquiv.{u} s n k).trans (bHomotopyEquiv s n)).simplyConnectedSpace

end Generators

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
