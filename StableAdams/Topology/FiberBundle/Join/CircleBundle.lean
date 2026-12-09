module

public import StableAdams.Topology.FiberBundle.Join.Circle
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial

@[expose] public section

/-!
# The contraction of `E_T` and the principal charts of `E_T → B_T`

* `shiftET` is the shift `S(z) = (0, z₀, z₁, …)`; `homotopyShift` deforms `z` to `S(z)` through
  the normalization of `(1 - s) z + s S(z)` (which never vanishes, `lin1_ne_zero`), and
  `homotopyBase` deforms `S(z)` to `e₀` through `cos(π s / 2) S(z) + sin(π s / 2) e₀`.
  Their concatenation `contraction` contracts `E_T` to `e₀`, so `E_T` is contractible.
* `U i = {[z] : z_i ≠ 0}` is open; `sec i [z] = (|z_i| / z_i) z` is a well-defined section over
  `U i`, continuous there; `chart i` is the principal chart `z ↦ ([z], |z_i| / z_i)` with inverse
  `(b, u) ↦ u⁻¹ sec i b` (the converted right action), a Mathlib `Trivialization Circle π`.
  Hence `π` is a Serre fibration (`isSerreFibration_π`).
-/

open Set Topology Metric Function ComplexConjugate Filter unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.CircleJoin

/-! ### The shift -/

/-- The successor embedding `ℕ ↪ ℕ`. -/
def succEmb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

/-- The shift `S(z) = (0, z₀, z₁, …)` of a finite-support sequence. -/
def shiftF (z : ℕ →₀ ℂ) : ℕ →₀ ℂ := Finsupp.embDomain succEmb z

@[simp] theorem shiftF_apply_zero (z : ℕ →₀ ℂ) : shiftF z 0 = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨n, h⟩; exact Nat.succ_ne_zero n h)

@[simp] theorem shiftF_apply_succ (z : ℕ →₀ ℂ) (n : ℕ) : shiftF z (n + 1) = z n :=
  Finsupp.embDomain_apply_self succEmb z n

theorem sqNorm_shiftF (z : ℕ →₀ ℂ) : sqNorm (shiftF z) = sqNorm z := by
  rw [sqNorm, shiftF, Finsupp.sum_embDomain]; rfl

theorem sqNorm_nonneg (w : ℕ →₀ ℂ) : 0 ≤ sqNorm w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_le_sqNorm (w : ℕ →₀ ℂ) (i : ℕ) : ‖w i‖ ^ 2 ≤ sqNorm w := by
  by_cases hi : w i = 0
  · rw [hi, norm_zero, zero_pow two_ne_zero]; exact sqNorm_nonneg w
  · exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finsupp.mem_support_iff.2 hi)

theorem sqNorm_pos {w : ℕ →₀ ℂ} (hw : w ≠ 0) : 0 < sqNorm w := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hw
  exact (pow_pos (norm_pos_iff.2 hi) 2).trans_le (sq_norm_le_sqNorm w i)

theorem val_ne_zero (z : ET) : z.1 ≠ 0 := by
  intro h
  have := z.2
  rw [h, sqNorm, Finsupp.sum_zero_index] at this
  exact zero_ne_one this

/-- The shift `S : E_T → E_T`. -/
def shiftET (z : ET) : ET := ⟨shiftF z.1, by rw [sqNorm_shiftF, z.2]⟩

@[simp] theorem shiftET_val (z : ET) : (shiftET z).1 = shiftF z.1 := rfl

/-! ### Finite-stage formulas -/

section Stage

variable {N : ℕ}

/-- `x ↦ (0, x)`, `ℂ^{N+1} → ℂ^{N+2}`. -/
def consv (x : Space N) : Space (N + 1) :=
  WithLp.toLp 2 (Fin.cons (0 : ℂ) x.ofLp : Fin (N + 2) → ℂ)

/-- `x ↦ (x, 0)`, `ℂ^{N+1} → ℂ^{N+2}`. -/
def snocv (x : Space N) : Space (N + 1) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp (0 : ℂ) : Fin (N + 2) → ℂ)

theorem continuous_consv : Continuous (consv (N := N)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_const.finCons (PiLp.continuous_ofLp 2 _))

theorem continuous_snocv : Continuous (snocv (N := N)) :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.finSnoc (A := fun _ => ℂ)
    (f := fun x : Space N => x.ofLp) (PiLp.continuous_ofLp 2 _) continuous_const)

theorem extend_add (u v : Space N) : extend N (u + v) = extend N u + extend N v := by
  ext i
  simp only [extend_apply, Finsupp.add_apply]
  unfold pad
  split_ifs <;> simp

theorem extend_smul (c : ℂ) (v : Space N) : extend N (c • v) = c • extend N v := by
  ext i
  simp [pad_smul]

theorem extend_consv (x : Space N) : extend (N + 1) (consv x) = shiftF (extend N x) := by
  ext i
  rcases i with _ | n
  · rw [extend_apply, shiftF_apply_zero, pad_of_lt _ (by omega)]
    rfl
  · rw [extend_apply, shiftF_apply_succ, extend_apply]
    by_cases h : n < N + 1
    · rw [pad_of_lt _ (by omega), pad_of_lt _ h]
      show (Fin.cons (0 : ℂ) x.ofLp : Fin (N + 2) → ℂ) (Fin.succ ⟨n, h⟩) = _
      rw [Fin.cons_succ]
    · rw [pad_of_le _ (by omega), pad_of_le _ (by omega)]

theorem extend_snocv (x : Space N) : extend (N + 1) (snocv x) = extend N x := by
  ext j
  exact pad_snoc x j

theorem extend_single (N : ℕ) :
    extend N (EuclideanSpace.single (0 : Fin (N + 1)) (1 : ℂ)) = Finsupp.single 0 1 := by
  ext i
  rw [extend_apply]
  by_cases h : i < N + 1
  · rw [pad_of_lt _ h, PiLp.single_apply]
    rcases i with _ | n
    · simp
    · simp [Fin.ext_iff]
  · rw [pad_of_le _ (by omega), Finsupp.single_apply, ite_eq_right (by omega)]

theorem stage_shiftET (x : Sph N) :
    (shiftET (stage N x)).1 = extend (N + 1) (consv x.1) := by
  rw [shiftET_val, stage_val, extend_consv]

end Stage

/-- A map into `E_T` whose values are paddings of a continuous map into `ℂ^{M+1}` is
continuous. -/
theorem continuous_ET_of_extend {Y : Type*} [TopologicalSpace Y] {M : ℕ} {f : Y → ET}
    {h : Y → Space M} (hc : Continuous h) (hf : ∀ y, (f y).1 = extend M (h y)) :
    Continuous f := by
  have hn : ∀ y, h y ∈ sphere (0 : Space M) 1 := fun y =>
    mem_sphere_zero_iff_norm.2 (norm_eq_one_of_extend (by rw [← hf y]; exact (f y).2))
  have : f = fun y => stage M ⟨h y, hn y⟩ := funext fun y => Subtype.ext (hf y)
  rw [this]
  exact (continuous_stage M).comp (hc.subtype_mk hn)

/-- A map out of `Y × E_T`, `Y` locally compact, is continuous once it is continuous on every
`Y × S(ℂ^{N+1})`. -/
theorem continuous_of_stage_prod {Y Z : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace Z] {f : Y × ET → Z}
    (h : ∀ N, Continuous fun p : Y × Sph N => f (p.1, stage N p.2)) : Continuous f := by
  refine isQuotientMap_sigmaStage.continuous_lift_prod_right ?_
  have h' : Continuous fun q : Σ N, Sph N × Y => f (q.2.2, sigmaStage ⟨q.1, q.2.1⟩) :=
    continuous_sigma fun N => (h N).comp continuous_swap
  refine ((h'.comp (Homeomorph.sigmaProdDistrib (Y := Y)
    (X := fun N => Sph N)).continuous).comp continuous_swap).congr ?_
  rintro ⟨y, N, x⟩
  rfl

theorem continuous_shiftET : Continuous shiftET :=
  continuous_of_stage fun _ =>
    continuous_ET_of_extend (continuous_consv.comp continuous_subtype_val) stage_shiftET

/-- The shift as a continuous self-map of `E_T`. -/
def shift : C(ET, ET) := ⟨shiftET, continuous_shiftET⟩

@[simp] theorem shift_apply_val (z : ET) : (shift z).1 = shiftF z.1 := rfl

/-! ### Normalization and the two homotopies -/

/-- Normalization `w ↦ w / ‖w‖`. -/
def normalize (w : ℕ →₀ ℂ) : ℕ →₀ ℂ := (((Real.sqrt (sqNorm w))⁻¹ : ℝ) : ℂ) • w

theorem sqNorm_normalize {w : ℕ →₀ ℂ} (hw : sqNorm w ≠ 0) : sqNorm (normalize w) = 1 := by
  rw [normalize, sqNorm_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (sqNorm_nonneg w), inv_mul_cancel₀ hw]

theorem normalize_of_sqNorm_eq_one {w : ℕ →₀ ℂ} (hw : sqNorm w = 1) : normalize w = w := by
  simp [normalize, hw]

theorem normalize_extend {N : ℕ} (v : Space N) :
    normalize (extend N v) = extend N (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by
  rw [normalize, sqNorm_extend, Real.sqrt_sq (norm_nonneg _), extend_smul]

/-- `(1 - s) z + s S(z)`. -/
def lin1 (s : ℝ) (z : ℕ →₀ ℂ) : ℕ →₀ ℂ := ((1 - s : ℝ) : ℂ) • z + (s : ℂ) • shiftF z

/-- `(1 - s) z + s S(z)` never vanishes for `z ≠ 0` (for every real `s`): at the index one past
the last nonzero coordinate `z_M`, its coordinate is `s z_M`. -/
theorem lin1_ne_zero (s : ℝ) {z : ℕ →₀ ℂ} (hz : z ≠ 0) : lin1 s z ≠ 0 := by
  intro h
  by_cases hs : s = 0
  · apply hz
    simpa [lin1, hs] using h
  · have hne : z.support.Nonempty := Finsupp.support_nonempty_iff.2 hz
    set M := z.support.max' hne with hMdef
    have hM : z M ≠ 0 := Finsupp.mem_support_iff.1 (z.support.max'_mem hne)
    have hM1 : z (M + 1) = 0 := by
      by_contra h1
      have := z.support.le_max' (M + 1) (Finsupp.mem_support_iff.2 h1)
      rw [← hMdef] at this
      omega
    have := DFunLike.congr_fun h (M + 1)
    simp only [lin1, Finsupp.add_apply, Finsupp.smul_apply, shiftF_apply_succ, hM1, smul_eq_mul,
      mul_zero, zero_add, Finsupp.coe_zero, Pi.zero_apply] at this
    exact hM ((mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 hs))

theorem sqNorm_lin1_pos (s : ℝ) (z : ET) : 0 < sqNorm (lin1 s z.1) :=
  sqNorm_pos (lin1_ne_zero s (val_ne_zero z))

/-- The first homotopy: `(s, z) ↦ ((1 - s) z + s S(z)) / ‖(1 - s) z + s S(z)‖`. -/
def homotopyShiftFun (p : I × ET) : ET :=
  ⟨normalize (lin1 p.1 p.2.1), sqNorm_normalize (sqNorm_lin1_pos _ _).ne'⟩

theorem homotopyShiftFun_val (p : I × ET) :
    (homotopyShiftFun p).1 = normalize (((1 - (p.1 : ℝ) : ℝ) : ℂ) • p.2.1 +
      ((p.1 : ℝ) : ℂ) • shiftF p.2.1) := rfl

theorem lin1_extend {N : ℕ} (s : ℝ) (x : Space N) :
    lin1 s (extend N x) =
      extend (N + 1) (((1 - s : ℝ) : ℂ) • snocv x + (s : ℂ) • consv x) := by
  rw [extend_add, extend_smul, extend_smul, extend_snocv, extend_consv]
  rfl

theorem continuous_homotopyShiftFun : Continuous homotopyShiftFun := by
  refine continuous_of_stage_prod fun N => ?_
  set v : I × Sph N → Space (N + 1) := fun p =>
    ((1 - (p.1 : ℝ) : ℝ) : ℂ) • snocv p.2.1 + ((p.1 : ℝ) : ℂ) • consv p.2.1 with hv
  have hvc : Continuous v := by
    have h1 : Continuous fun p : I × Sph N => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun p : I × Sph N => (p.2 : Space N) :=
      continuous_subtype_val.comp continuous_snd
    have h3 : Continuous fun p : I × Sph N => ((1 - (p.1 : ℝ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))
    exact (h3.smul (continuous_snocv.comp h2)).add (h1.smul (continuous_consv.comp h2))
  have hv0 : ∀ p, v p ≠ 0 := by
    intro p h0
    have := sqNorm_lin1_pos (p.1 : ℝ) (stage N p.2)
    rw [stage_val, lin1_extend, sqNorm_extend] at this
    have h0' : ((1 - (p.1 : ℝ) : ℝ) : ℂ) • snocv p.2.1 + ((p.1 : ℝ) : ℂ) • consv p.2.1 = 0 := h0
    rw [h0', norm_zero] at this
    norm_num at this
  refine continuous_ET_of_extend (h := fun p => ((‖v p‖⁻¹ : ℝ) : ℂ) • v p) ?_ ?_
  · exact (Complex.continuous_ofReal.comp ((continuous_norm.comp hvc).inv₀
      fun p => norm_ne_zero_iff.2 (hv0 p))).smul hvc
  · intro p
    show normalize (lin1 (p.1 : ℝ) (extend N p.2.1)) = _
    rw [lin1_extend, normalize_extend]

theorem lin1_zero (z : ℕ →₀ ℂ) : lin1 0 z = z := by simp [lin1]

theorem lin1_one (z : ℕ →₀ ℂ) : lin1 1 z = shiftF z := by simp [lin1]

/-- **First homotopy** `z ≃ S(z)`: normalize `(1 - s) z + s S(z)`. -/
def homotopyShift : ContinuousMap.Homotopy (ContinuousMap.id ET) shift where
  toFun := homotopyShiftFun
  continuous_toFun := continuous_homotopyShiftFun
  map_zero_left z := Subtype.ext (by
    show normalize (lin1 0 z.1) = z.1
    rw [lin1_zero, normalize_of_sqNorm_eq_one z.2])
  map_one_left z := Subtype.ext (by
    show normalize (lin1 1 z.1) = shiftF z.1
    rw [lin1_one, normalize_of_sqNorm_eq_one (by rw [sqNorm_shiftF, z.2])])

theorem homotopyShift_apply_val (s : I) (z : ET) :
    (homotopyShift (s, z)).1 =
      normalize (((1 - (s : ℝ) : ℝ) : ℂ) • z.1 + ((s : ℝ) : ℂ) • shiftF z.1) := rfl

/-- `cos(π s / 2) S(z) + sin(π s / 2) e₀`. -/
def lin2 (s : ℝ) (z : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  ((Real.cos (Real.pi * s / 2) : ℝ) : ℂ) • shiftF z +
    ((Real.sin (Real.pi * s / 2) : ℝ) : ℂ) • Finsupp.single 0 1

theorem norm_sq_cons_add {N : ℕ} (c d : ℝ) (x : Space N) :
    ‖((c : ℂ) • consv x + (d : ℂ) • EuclideanSpace.single (0 : Fin (N + 2)) (1 : ℂ) :
      Space (N + 1))‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, consv, smul_eq_mul, Fin.cons_zero, Fin.cons_succ,
    PiLp.single_apply, mul_zero, zero_add, ite_true, mul_one]
  have hs : ∀ j : Fin (N + 1), (Fin.succ j = (0 : Fin (N + 2))) = False := fun j =>
    eq_false (Fin.succ_ne_zero j)
  simp only [hs, ite_false, mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem lin2_extend {N : ℕ} (s : ℝ) (x : Space N) :
    lin2 s (extend N x) = extend (N + 1)
      (((Real.cos (Real.pi * s / 2) : ℝ) : ℂ) • consv x +
        ((Real.sin (Real.pi * s / 2) : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin (N + 2)) 1) := by
  rw [extend_add, extend_smul, extend_smul, extend_consv, extend_single]
  rfl

theorem sqNorm_lin2 (s : ℝ) (z : ET) : sqNorm (lin2 s z.1) = 1 := by
  obtain ⟨N, x, hx⟩ := exists_stage z
  rw [← hx, stage_val, lin2_extend, sqNorm_extend, norm_sq_cons_add,
    mem_sphere_zero_iff_norm.1 x.2]
  simp [Real.cos_sq_add_sin_sq]

/-- The second homotopy: `(s, z) ↦ cos(π s / 2) S(z) + sin(π s / 2) e₀`. -/
def homotopyBaseFun (p : I × ET) : ET := ⟨lin2 p.1 p.2.1, sqNorm_lin2 _ _⟩

theorem continuous_homotopyBaseFun : Continuous homotopyBaseFun := by
  refine continuous_of_stage_prod fun N => ?_
  refine continuous_ET_of_extend (h := fun p : I × Sph N =>
    ((Real.cos (Real.pi * (p.1 : ℝ) / 2) : ℝ) : ℂ) • consv p.2.1 +
      ((Real.sin (Real.pi * (p.1 : ℝ) / 2) : ℝ) : ℂ) •
        EuclideanSpace.single (0 : Fin (N + 2)) 1) ?_ fun p => lin2_extend _ _
  have hs : Continuous fun p : I × Sph N => Real.pi * (p.1 : ℝ) / 2 :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).div_const _
  exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hs)).smul
    (continuous_consv.comp (continuous_subtype_val.comp continuous_snd))).add
    ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp hs)).smul continuous_const)

/-- **Second homotopy** `S(z) ≃ e₀`: `cos(π s / 2) S(z) + sin(π s / 2) e₀`. -/
def homotopyBase : ContinuousMap.Homotopy shift (ContinuousMap.const ET e₀) where
  toFun := homotopyBaseFun
  continuous_toFun := continuous_homotopyBaseFun
  map_zero_left z := Subtype.ext (by
    show lin2 0 z.1 = shiftF z.1
    simp [lin2])
  map_one_left z := Subtype.ext (by
    show lin2 1 z.1 = Finsupp.single 0 1
    simp [lin2])

theorem homotopyBase_apply_val (s : I) (z : ET) :
    (homotopyBase (s, z)).1 =
      ((Real.cos (Real.pi * s / 2) : ℝ) : ℂ) • shiftF z.1 +
        ((Real.sin (Real.pi * s / 2) : ℝ) : ℂ) • e₀.1 := rfl

/-- **The contraction of `E_T` to `e₀`**: `homotopyShift` on `[0, 1/2]`, then `homotopyBase` on
`[1/2, 1]`. -/
def contraction : ContinuousMap.Homotopy (ContinuousMap.id ET) (ContinuousMap.const ET e₀) :=
  homotopyShift.trans homotopyBase

/-- **`E_T` is contractible.** -/
instance : ContractibleSpace ET :=
  (contractible_iff_id_nullhomotopic ET).2 ⟨e₀, ⟨contraction⟩⟩

/-! ### The principal charts -/

/-- `wt i [z] = |z_i|²`. -/
def wt (i : ℕ) (b : BT) : ℝ := (matrixEntry i i b).re

theorem wt_π (i : ℕ) (z : ET) : wt i (π z) = ‖z.1 i‖ ^ 2 := by
  show (z.1 i * conj (z.1 i)).re = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem continuous_wt (i : ℕ) : Continuous (wt i) :=
  Complex.continuous_re.comp (continuous_matrixEntry i i)

/-- The chart domain `U_i = {[z] : z_i ≠ 0}`. -/
def U (i : ℕ) : Set BT := {b | 0 < wt i b}

theorem mem_U_π {i : ℕ} {z : ET} : π z ∈ U i ↔ z.1 i ≠ 0 := by
  show 0 < wt i (π z) ↔ _
  rw [wt_π]
  constructor
  · intro h h0
    rw [h0, norm_zero] at h
    norm_num at h
  · intro h
    exact pow_pos (norm_pos_iff.2 h) 2

theorem isOpen_U (i : ℕ) : IsOpen (U i) := isOpen_lt continuous_const (continuous_wt i)

theorem exists_mem_U (b : BT) : ∃ i, b ∈ U i := by
  obtain ⟨z, rfl⟩ := π_surjective b
  obtain ⟨i, hi⟩ := exists_coord_ne_zero z
  exact ⟨i, mem_U_π.2 hi⟩

theorem cfac_op_circleOf {a : ℂ} (ha : a ≠ 0) :
    cfac (MulOpposite.op (circleOf a)) = (‖a‖ : ℂ) / a := by
  show ((circleOf a : Circle) : ℂ)⁻¹ = _
  rw [coe_circleOf ha, inv_div]

/-- The raw section `z ↦ (|z_i| / z_i) z` (with a junk value `e₀` where `z_i = 0`). -/
def secRaw (i : ℕ) (z : ET) : ET :=
  if z.1 i = 0 then e₀ else MulOpposite.op (circleOf (z.1 i)) • z

theorem secRaw_smul (i : ℕ) (u : Circleᵐᵒᵖ) (z : ET) : secRaw i (u • z) = secRaw i z := by
  have hz : (u • z).1 i = cfac u * z.1 i := by
    rw [smul_val, Finsupp.smul_apply, smul_eq_mul]
  unfold secRaw
  by_cases h : z.1 i = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [hz, h, mul_zero])]
  · have h' : (u • z).1 i ≠ 0 := by rw [hz]; exact mul_ne_zero (cfac_ne_zero u) h
    rw [ite_eq_right h, ite_eq_right h']
    apply Subtype.ext
    show cfac (MulOpposite.op (circleOf ((u • z).1 i))) • (u • z).1 =
      cfac (MulOpposite.op (circleOf (z.1 i))) • z.1
    rw [cfac_op_circleOf h', cfac_op_circleOf h, hz, smul_val, smul_smul, norm_mul, norm_cfac,
      one_mul]
    congr 1
    have := cfac_ne_zero u
    field_simp

/-- **The section** `σ_i [z] = (|z_i| / z_i) z`, well defined on orbits. -/
def sec (i : ℕ) : BT → ET :=
  Quotient.lift (secRaw i) (by
    rintro a b h
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 h
    exact secRaw_smul i u b)

theorem sec_π_eq {i : ℕ} {z : ET} (hz : z.1 i ≠ 0) :
    sec i (π z) = MulOpposite.op (circleOf (z.1 i)) • z := by
  show secRaw i z = _
  rw [secRaw, ite_eq_right hz]

/-- The defining formula `σ_i [z] = (|z_i| / z_i) z`. -/
theorem sec_π_val {i : ℕ} {z : ET} (hz : z.1 i ≠ 0) :
    (sec i (π z)).1 = ((‖z.1 i‖ : ℂ) / z.1 i) • z.1 := by
  rw [sec_π_eq hz, smul_val, cfac_op_circleOf hz]

theorem sec_π_coord {i : ℕ} {z : ET} (hz : z.1 i ≠ 0) : (sec i (π z)).1 i = ‖z.1 i‖ := by
  rw [sec_π_val hz, Finsupp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hz]

theorem π_sec {i : ℕ} {b : BT} (hb : b ∈ U i) : π (sec i b) = b := by
  obtain ⟨z, rfl⟩ := π_surjective b
  rw [sec_π_eq (mem_U_π.1 hb), π_smul]

theorem continuousAt_circleOf {a : ℂ} (ha : a ≠ 0) : ContinuousAt circleOf a := by
  have hind : IsInducing (fun c : Circle => (c : ℂ)) := IsInducing.subtypeVal
  rw [hind.continuousAt_iff]
  have : (fun c : Circle => (c : ℂ)) ∘ circleOf =ᶠ[𝓝 a] fun b => b / (‖b‖ : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds ha] with b hb using coe_circleOf hb
  refine ContinuousAt.congr ?_ this.symm
  exact continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simpa using ha)

/-- The section is continuous on `U_i`. -/
theorem continuousOn_sec (i : ℕ) : ContinuousOn (sec i) (U i) := by
  refine continuousOn_of_forall_continuousAt fun b hb => ?_
  obtain ⟨z, rfl⟩ := π_surjective b
  have hz := mem_U_π.1 hb
  rw [← isOpenQuotientMap_π.continuousAt_comp_iff]
  have heq : (fun w : ET => MulOpposite.op (circleOf (coord i w)) • w) =ᶠ[𝓝 z] sec i ∘ π := by
    filter_upwards [(isOpen_ne_fun (continuous_coord i) continuous_const).mem_nhds hz] with w hw
    exact (sec_π_eq hw).symm
  refine ContinuousAt.congr ?_ heq
  have h1 : ContinuousAt (fun w : ET => MulOpposite.op (circleOf (coord i w))) z :=
    MulOpposite.continuous_op.continuousAt.comp
      ((continuousAt_circleOf (a := coord i z) hz).comp (continuous_coord i).continuousAt)
  exact h1.smul continuousAt_id

/-- `π` as a bundled continuous map. -/
def πC : C(ET, BT) := ⟨π, continuous_π⟩

/-- **The principal chart** over `U_i`: `z ↦ ([z], |z_i| / z_i)`, with inverse
`(b, u) ↦ u⁻¹ σ_i(b)` given by the converted right action. -/
def chart (i : ℕ) : Bundle.Trivialization Circle πC where
  toFun z := (π z, (circleOf (z.1 i))⁻¹)
  invFun q := MulOpposite.op q.2 • sec i q.1
  source := π ⁻¹' U i
  target := U i ×ˢ univ
  map_source' z hz := ⟨hz, mem_univ _⟩
  map_target' q hq := by
    show π (MulOpposite.op q.2 • sec i q.1) ∈ U i
    rw [π_smul, π_sec hq.1]
    exact hq.1
  left_inv' z hz := by
    show MulOpposite.op (circleOf (z.1 i))⁻¹ • sec i (π z) = z
    rw [sec_π_eq (mem_U_π.1 hz), smul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
      MulOpposite.op_one, one_smul]
  right_inv' q hq := by
    obtain ⟨b, u⟩ := q
    obtain ⟨z, rfl⟩ := π_surjective b
    have hz := mem_U_π.1 hq.1
    show (π (MulOpposite.op u • sec i (π z)),
      (circleOf ((MulOpposite.op u • sec i (π z)).1 i))⁻¹) = (π z, u)
    rw [π_smul, π_sec hq.1, smul_val, Finsupp.smul_apply, smul_eq_mul, sec_π_coord hz,
      mul_comm]
    have hpos : 0 < ‖z.1 i‖ := norm_pos_iff.2 hz
    have : cfac (MulOpposite.op u) = ((u⁻¹ : Circle) : ℂ) := rfl
    rw [this, circleOf_real_mul hpos, inv_inv]
  open_source := (isOpen_U i).preimage continuous_π
  open_target := (isOpen_U i).prod isOpen_univ
  continuousOn_toFun := by
    refine continuous_π.continuousOn.prodMk (continuousOn_of_forall_continuousAt fun z hz => ?_)
    exact ((continuousAt_circleOf (a := coord i z) (mem_U_π.1 hz)).comp
      (continuous_coord i).continuousAt).inv
  continuousOn_invFun :=
    (MulOpposite.continuous_op.comp continuous_snd).continuousOn.smul
      ((continuousOn_sec i).comp continuousOn_fst fun _ hq => hq.1)
  baseSet := U i
  open_baseSet := isOpen_U i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem chart_apply (i : ℕ) (z : ET) : chart i z = (π z, (circleOf (z.1 i))⁻¹) := rfl

theorem chart_baseSet (i : ℕ) : (chart i).baseSet = U i := rfl

/-- The inverse chart `(b, u) ↦ u⁻¹ σ_i(b)`, as the converted right action. -/
theorem chart_symm_apply (i : ℕ) (q : BT × Circle) :
    (chart i).toOpenPartialHomeomorph.symm q = MulOpposite.op q.2 • sec i q.1 := rfl

theorem chart_symm_apply_val (i : ℕ) (q : BT × Circle) :
    ((chart i).toOpenPartialHomeomorph.symm q).1 = ((q.2⁻¹ : Circle) : ℂ) • (sec i q.1).1 :=
  rfl

/-- **`π : E_T → B_T` is a Serre fibration**, by local triviality over the charts `U_i`. -/
theorem isSerreFibration_π : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration πC :=
  StableAdams.ArithmeticFractureSquare.Serre.isSerreFibration_of_locallyTrivial (F := Circle) fun b => by
    obtain ⟨i, hi⟩ := exists_mem_U b
    exact ⟨chart i, hi⟩

end StableAdams.ArithmeticFractureSquare.CircleJoin
