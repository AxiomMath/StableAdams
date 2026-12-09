module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.OpenSubspace

@[expose] public section

/-!
# The analytic circle weak-join model

`T = Circle`. `E_T` (`ET`) is the type of finite-support complex sequences `z : ℕ →₀ ℂ` with
`Σ |z_i|² = 1`, with the final topology of the stage maps `stage N : S(ℂ^{N+1}) → E_T` appending
zeros (the topology is *defined* as `⨆ N, coinduced (stage N)`, not a norm topology).
The converted right action of `T` is the left action of `Tᵐᵒᵖ` given by `op u • z = u⁻¹ z`;
`B_T = E_T / T` (`BT`) is its orbit quotient with projection `π`, and `e₀ = (1, 0, …)`,
`b₀ = π e₀`.

* `E_T` and `B_T` are Hausdorff and compactly generated (in every universe);
* the action is continuous and `π` is an open quotient map;
* `joinVec` maps the labelled simplex `JoinPre N = Δ^N × T^{N+1}` continuously into `S(ℂ^{N+1})`
  by `(t, u) ↦ (√tᵢ uᵢ)`.
-/

open Set Topology Metric Function ComplexConjugate

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CircleJoin

/-! ### Finite spheres and padding by zeros -/

/-- The complex Euclidean space `ℂ^{N+1}`. -/
abbrev Space (N : ℕ) : Type := EuclideanSpace ℂ (Fin (N + 1))

/-- The unit sphere `S(ℂ^{N+1})`. -/
abbrev Sph (N : ℕ) : Type := sphere (0 : Space N) 1

/-- The `i`-th coordinate of `x ∈ ℂ^{N+1}`, extended by zero for `i > N`. -/
def pad (N : ℕ) (x : Space N) (i : ℕ) : ℂ := if h : i < N + 1 then x.ofLp ⟨i, h⟩ else 0

theorem pad_of_lt {N : ℕ} (x : Space N) {i : ℕ} (h : i < N + 1) : pad N x i = x.ofLp ⟨i, h⟩ :=
  by simp [pad, h]

theorem pad_of_le {N : ℕ} (x : Space N) {i : ℕ} (h : N + 1 ≤ i) : pad N x i = 0 :=
  by simp [pad]; omega

theorem pad_fin {N : ℕ} (x : Space N) (i : Fin (N + 1)) : pad N x i = x.ofLp i :=
  pad_of_lt x i.2

theorem continuous_pad (N i : ℕ) : Continuous fun x : Space N => pad N x i := by
  unfold pad
  split_ifs
  · exact PiLp.continuous_apply 2 _ _
  · exact continuous_const

theorem pad_smul {N : ℕ} (c : ℂ) (x : Space N) (i : ℕ) : pad N (c • x) i = c * pad N x i := by
  unfold pad
  split_ifs <;> simp

/-- `Σ |z_i|²` of a finite-support sequence. -/
def sqNorm (z : ℕ →₀ ℂ) : ℝ := z.sum fun _ a => ‖a‖ ^ 2

theorem sqNorm_smul (c : ℂ) (z : ℕ →₀ ℂ) : sqNorm (c • z) = ‖c‖ ^ 2 * sqNorm z := by
  rw [sqNorm, Finsupp.sum_smul_index' (by simp), sqNorm, Finsupp.mul_sum]
  simp [mul_pow]

/-- The finite-support sequence obtained from `x ∈ ℂ^{N+1}` by appending zeros. -/
def extend (N : ℕ) (x : Space N) : ℕ →₀ ℂ :=
  Finsupp.onFinset (Finset.range (N + 1)) (pad N x) (by
    intro i hi
    by_contra h
    exact hi (pad_of_le x (by simpa using h)))

@[simp] theorem extend_apply {N : ℕ} (x : Space N) (i : ℕ) : extend N x i = pad N x i := rfl

theorem sqNorm_extend {N : ℕ} (x : Space N) : sqNorm (extend N x) = ‖x‖ ^ 2 := by
  rw [sqNorm, extend, Finsupp.onFinset_sum _ (by simp), EuclideanSpace.norm_sq_eq,
    ← Fin.sum_univ_eq_sum_range (fun i => ‖pad N x i‖ ^ 2)]
  simp [pad_fin]

/-! ### The weak sphere `E_T` -/

/-- `E_T`: finite-support complex sequences of unit `ℓ²`-norm. -/
def ET : Type := {z : ℕ →₀ ℂ // sqNorm z = 1}

/-- The stage map `S(ℂ^{N+1}) → E_T`, appending zeros. -/
def stage (N : ℕ) (x : Sph N) : ET :=
  ⟨extend N x.1, by rw [sqNorm_extend, mem_sphere_zero_iff_norm.1 x.2, one_pow]⟩

@[simp] theorem stage_val {N : ℕ} (x : Sph N) : (stage N x).1 = extend N x.1 := rfl

/-- The final (weak) topology from the finite spheres. -/
instance : TopologicalSpace ET := ⨆ N, TopologicalSpace.coinduced (stage N) inferInstance

theorem continuous_stage (N : ℕ) : Continuous (stage N) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun N => TopologicalSpace.coinduced (stage N) _) N)

theorem isOpen_ET_iff {U : Set ET} : IsOpen U ↔ ∀ N, IsOpen (stage N ⁻¹' U) := by
  show IsOpen[⨆ N, TopologicalSpace.coinduced (stage N) _] U ↔ _
  rw [isOpen_iSup_iff]
  rfl

theorem continuous_of_stage {Y : Type*} [TopologicalSpace Y] {f : ET → Y}
    (h : ∀ N, Continuous (f ∘ stage N)) : Continuous f :=
  continuous_iSup_dom.2 fun N => continuous_coinduced_dom.2 (h N)

/-- Truncation of a sequence to its first `N + 1` coordinates. -/
def truncate (N : ℕ) (z : ℕ →₀ ℂ) : Space N := WithLp.toLp 2 fun i => z i

theorem extend_truncate {N : ℕ} {z : ℕ →₀ ℂ} (h : z.support ⊆ Finset.range (N + 1)) :
    extend N (truncate N z) = z := by
  ext i
  rw [extend_apply]
  by_cases hi : i < N + 1
  · rw [pad_of_lt _ hi]; rfl
  · rw [pad_of_le _ (by omega)]
    symm
    by_contra hz
    exact hi (Finset.mem_range.1 (h (Finsupp.mem_support_iff.2 hz)))

theorem exists_support_subset (z : ℕ →₀ ℂ) : ∃ N, z.support ⊆ Finset.range (N + 1) :=
  ⟨z.support.sup id, fun _ hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩

theorem norm_eq_one_of_extend {N : ℕ} {x : Space N} (h : sqNorm (extend N x) = 1) : ‖x‖ = 1 := by
  rw [sqNorm_extend] at h
  have := norm_nonneg x
  nlinarith

theorem exists_stage (z : ET) : ∃ N x, stage N x = z := by
  obtain ⟨N, hN⟩ := exists_support_subset z.1
  have hx : truncate N z.1 ∈ sphere (0 : Space N) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact norm_eq_one_of_extend (by rw [extend_truncate hN]; exact z.2)
  exact ⟨N, ⟨_, hx⟩, Subtype.ext (extend_truncate hN)⟩

/-- All stages at once. -/
def sigmaStage (p : Σ N, Sph N) : ET := stage p.1 p.2

/-- The disjoint union of the finite spheres maps quotiently onto `E_T`. -/
theorem isQuotientMap_sigmaStage : IsQuotientMap sigmaStage := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun U => ?_, fun z => ?_⟩
  · rw [isOpen_sigma_iff, isOpen_ET_iff]
    rfl
  · obtain ⟨N, x, h⟩ := exists_stage z
    exact ⟨⟨N, x⟩, h⟩

/-- The coordinate functions `z ↦ z_i`. -/
def coord (i : ℕ) (z : ET) : ℂ := z.1 i

theorem continuous_coord (i : ℕ) : Continuous (coord i) :=
  continuous_of_stage fun N => (continuous_pad N i).comp continuous_subtype_val

instance : T2Space ET :=
  T2Space.of_injective_continuous (f := fun z : ET => fun i => coord i z)
    (fun _ _ h => Subtype.ext (Finsupp.ext (congrFun h))) (continuous_pi continuous_coord)

/-- `E_T` is compactly generated, in every universe. -/
instance : UCompactlyGeneratedSpace.{u} ET :=
  uCompactlyGeneratedSpace_of_coinduced isQuotientMap_sigmaStage.continuous
    isQuotientMap_sigmaStage.eq_coinduced

instance : IsGeneratedBy CompactTest.tests.{u} ET :=
  CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace ET

/-- The base point `e₀ = (1, 0, 0, …)`. -/
def e₀ : ET := ⟨Finsupp.single 0 1, by simp [sqNorm, Finsupp.sum_single_index]⟩

/-! ### The converted right action -/

/-- The scalar `u⁻¹ ∈ ℂ` by which `op u` acts in the converted right action. -/
def cfac (u : Circleᵐᵒᵖ) : ℂ := Circle.coeHom u.unop⁻¹

@[simp] theorem norm_cfac (u : Circleᵐᵒᵖ) : ‖cfac u‖ = 1 := Circle.norm_coe _

@[simp] theorem cfac_one : cfac 1 = 1 := by
  simp [cfac]

theorem cfac_mul (u v : Circleᵐᵒᵖ) : cfac (u * v) = cfac u * cfac v := by
  simp only [cfac, MulOpposite.unop_mul, mul_inv_rev, map_mul]

theorem cfac_mul_conj (u : Circleᵐᵒᵖ) : cfac u * conj (cfac u) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cfac]; simp

theorem cfac_ne_zero (u : Circleᵐᵒᵖ) : cfac u ≠ 0 := by
  intro h; simpa [h] using norm_cfac u

theorem continuous_cfac : Continuous cfac := by
  have h1 : Continuous fun c : Circle => (c : ℂ) := continuous_subtype_val
  exact h1.comp ((continuous_inv (G := Circle)).comp MulOpposite.continuous_unop)

/-- `op c⁻¹` acts by `c`. -/
theorem cfac_op_inv (c : Circle) : cfac (MulOpposite.op c⁻¹) = c := by
  show Circle.coeHom (c⁻¹)⁻¹ = c
  rw [inv_inv]; rfl

/-- The converted right action on the finite spheres: `op u • x = u⁻¹ x`. -/
instance (N : ℕ) : MulAction Circleᵐᵒᵖ (Sph N) where
  smul u x := ⟨cfac u • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_cfac, one_mul,
      mem_sphere_zero_iff_norm.1 x.2]⟩
  one_smul x := Subtype.ext (by
    show cfac 1 • x.1 = x.1
    rw [cfac_one, one_smul])
  mul_smul u v x := Subtype.ext (by
    show cfac (u * v) • x.1 = cfac u • (cfac v • x.1)
    rw [smul_smul, cfac_mul])

theorem sph_smul_val {N : ℕ} (u : Circleᵐᵒᵖ) (x : Sph N) : (u • x).1 = cfac u • x.1 := rfl

/-- The converted right action on `E_T`: `op u • z = u⁻¹ z`. -/
instance : MulAction Circleᵐᵒᵖ ET where
  smul u z := ⟨cfac u • z.1, by rw [sqNorm_smul, norm_cfac, z.2]; norm_num⟩
  one_smul z := Subtype.ext (by
    show cfac 1 • z.1 = z.1
    rw [cfac_one, one_smul])
  mul_smul u v z := Subtype.ext (by
    show cfac (u * v) • z.1 = cfac u • (cfac v • z.1)
    rw [smul_smul, cfac_mul])

theorem smul_val (u : Circleᵐᵒᵖ) (z : ET) : (u • z).1 = cfac u • z.1 := rfl

/-- The action is the converted right action `z · u = u⁻¹ z` of `T`. -/
theorem op_smul_val (u : Circle) (z : ET) : (MulOpposite.op u • z).1 = ((u⁻¹ : Circle) : ℂ) • z.1 :=
  rfl

theorem stage_smul {N : ℕ} (u : Circleᵐᵒᵖ) (x : Sph N) : stage N (u • x) = u • stage N x := by
  apply Subtype.ext
  ext i
  simp [sph_smul_val, smul_val, pad_smul]

instance (N : ℕ) : ContinuousSMul Circleᵐᵒᵖ (Sph N) := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  exact (continuous_cfac.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)

/-- The action on `E_T` is continuous: the product of the quotient map from the finite spheres
with the locally compact group is still a quotient map. -/
instance : ContinuousSMul Circleᵐᵒᵖ ET := by
  refine ⟨isQuotientMap_sigmaStage.continuous_lift_prod_right ?_⟩
  have h : Continuous fun q : Σ N, Sph N × Circleᵐᵒᵖ => sigmaStage ⟨q.1, q.2.2 • q.2.1⟩ :=
    continuous_sigma fun N => (continuous_stage N).comp (continuous_snd.smul continuous_fst)
  refine ((h.comp (Homeomorph.sigmaProdDistrib (Y := Circleᵐᵒᵖ)
    (X := fun N => Sph N)).continuous).comp continuous_swap).congr ?_
  rintro ⟨u, N, x⟩
  exact stage_smul u x

/-! ### The base `B_T` -/

/-- `B_T = E_T / T`, the orbit space of the converted action. -/
def BT : Type := Quotient (MulAction.orbitRel Circleᵐᵒᵖ ET)

instance : TopologicalSpace BT := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The projection `π : E_T → B_T`. -/
def π : ET → BT := Quotient.mk _

theorem continuous_π : Continuous π := continuous_quotient_mk'

theorem isQuotientMap_π : IsQuotientMap π := isQuotientMap_quotient_mk'

theorem π_surjective : Surjective π := Quotient.mk_surjective

/-- `π` is an open quotient map. -/
theorem isOpenQuotientMap_π : IsOpenQuotientMap π :=
  ⟨π_surjective, continuous_π, CompactTest.isOpenMap_orbit_mk⟩

theorem π_eq_iff {z w : ET} : π z = π w ↔ ∃ u : Circleᵐᵒᵖ, u • w = z := by
  show Quotient.mk _ z = Quotient.mk _ w ↔ _
  rw [Quotient.eq]
  exact MulAction.mem_orbit_iff

theorem π_smul (u : Circleᵐᵒᵖ) (z : ET) : π (u • z) = π z := π_eq_iff.2 ⟨u, rfl⟩

instance : UCompactlyGeneratedSpace.{u} BT :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} (Quotient _))

instance : IsGeneratedBy CompactTest.tests.{u} BT :=
  CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace BT

/-- The orbit-invariant matrix entries `[z] ↦ z_i \bar z_j`. -/
def matrixEntry (i j : ℕ) : BT → ℂ :=
  Quotient.lift (fun z : ET => z.1 i * conj (z.1 j)) (by
    rintro a b h
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 h
    show (cfac u • b.1) i * conj ((cfac u • b.1) j) = _
    simp only [Finsupp.smul_apply, smul_eq_mul, map_mul]
    linear_combination (b.1 i * conj (b.1 j)) * cfac_mul_conj u)

theorem continuous_matrixEntry (i j : ℕ) : Continuous (matrixEntry i j) :=
  Continuous.quotient_lift ((continuous_coord i).mul
    (Complex.continuous_conj.comp (continuous_coord j))) _

theorem exists_coord_ne_zero (z : ET) : ∃ i, z.1 i ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : z.1 = 0 := Finsupp.ext h
  have := z.2
  rw [h0, sqNorm, Finsupp.sum_zero_index] at this
  exact zero_ne_one this

/-- Two unit sequences with the same matrix entries are in the same orbit. -/
theorem π_eq_of_matrix {z w : ET} (h : ∀ i j, z.1 i * conj (z.1 j) = w.1 i * conj (w.1 j)) :
    π z = π w := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero z
  have hii := h i i
  rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_inj] at hii
  have hwi : w.1 i ≠ 0 := by
    intro h0
    rw [h0, map_zero, Complex.normSq_eq_zero] at hii
    exact hi hii
  have hcw : conj (w.1 i) ≠ 0 := (map_ne_zero _).2 hwi
  set c : ℂ := conj (z.1 i) / conj (w.1 i)
  have hc : c ∈ Submonoid.unitSphere ℂ := by
    show c ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, RCLike.norm_conj, RCLike.norm_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at *
    rw [div_eq_one_iff_eq (norm_ne_zero_iff.2 hwi)]
    nlinarith [norm_nonneg (z.1 i), norm_nonneg (w.1 i)]
  let cc : Circle := ⟨c, hc⟩
  symm
  refine π_eq_iff.2 ⟨MulOpposite.op cc⁻¹, Subtype.ext (Finsupp.ext fun j => ?_)⟩
  rw [smul_val, cfac_op_inv, Finsupp.smul_apply, smul_eq_mul]
  show c * z.1 j = w.1 j
  have hj := h j i
  simp only [c]
  field_simp
  linear_combination hj

instance : T2Space BT :=
  T2Space.of_injective_continuous (f := fun b : BT => fun ij : ℕ × ℕ => matrixEntry ij.1 ij.2 b)
    (by
      intro a b hab
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact π_eq_of_matrix fun i j => congrFun hab (i, j))
    (continuous_pi fun ij => continuous_matrixEntry ij.1 ij.2)

/-! ### Finite joins of circles -/

/-- A complex number of norm one as an element of the circle. -/
def mkCircle (a : ℂ) (h : ‖a‖ = 1) : Circle where
  val := a
  property := mem_sphere_zero_iff_norm.2 h

@[simp] theorem coe_mkCircle (a : ℂ) (h : ‖a‖ = 1) : (mkCircle a h : ℂ) = a := rfl

theorem norm_div_norm {a : ℂ} (h : a ≠ 0) : ‖a / (‖a‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h)]

/-- The polar label `z / |z|` of a nonzero complex number (and `1` at `0`). -/
def circleOf (a : ℂ) : Circle :=
  if h : a = 0 then 1 else mkCircle (a / (‖a‖ : ℂ)) (norm_div_norm h)

theorem coe_circleOf {a : ℂ} (h : a ≠ 0) : (circleOf a : ℂ) = a / (‖a‖ : ℂ) := by
  simp [circleOf, h]

theorem circleOf_real_mul {r : ℝ} (hr : 0 < r) (u : Circle) : circleOf ((r : ℂ) * u) = u := by
  have hne : (r : ℂ) * u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)
  apply Circle.ext
  rw [coe_circleOf hne, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  field_simp [Complex.ofReal_ne_zero.2 hr.ne']

/-- The labelled simplex `Δ^N × T^{N+1}`. -/
abbrev JoinPre (N : ℕ) : Type := stdSimplex ℝ (Fin (N + 1)) × (Fin (N + 1) → Circle)

instance (N : ℕ) : CompactSpace (stdSimplex ℝ (Fin (N + 1))) :=
  isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (N + 1)))

/-- The vector `(√tᵢ uᵢ)ᵢ`. -/
def joinVec {N : ℕ} (p : JoinPre N) : Space N :=
  WithLp.toLp 2 fun i => (Real.sqrt (p.1.1 i) : ℂ) * p.2 i

theorem norm_sqrt_mul (t : ℝ) (ht : 0 ≤ t) (u : Circle) :
    ‖(Real.sqrt t : ℂ) * u‖ ^ 2 = t := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ht]

theorem joinVec_mem {N : ℕ} (p : JoinPre N) : joinVec p ∈ sphere (0 : Space N) 1 := by
  have h : ‖joinVec p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [joinVec]
    rw [← p.1.2.2]
    exact Finset.sum_congr rfl fun i _ => norm_sqrt_mul _ (p.1.2.1 i) _
  rw [mem_sphere_zero_iff_norm]
  have := norm_nonneg (joinVec p)
  nlinarith

theorem continuous_joinVec (N : ℕ) : Continuous (joinVec (N := N)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))).mul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

theorem pad_snoc {N : ℕ} (x : Space N) (j : ℕ) :
    pad (N + 1) (WithLp.toLp 2 (Fin.snoc x.ofLp 0)) j = pad N x j := by
  by_cases h : j < N + 1
  · rw [pad_of_lt _ (by omega), pad_of_lt _ h]
    show Fin.snoc (α := fun _ => ℂ) x.ofLp 0 (Fin.castSucc ⟨j, h⟩) = _
    rw [Fin.snoc_castSucc]
  · rw [pad_of_le x (by omega)]
    by_cases h' : j < N + 2
    · rw [pad_of_lt _ h']
      have : (⟨j, h'⟩ : Fin (N + 2)) = Fin.last (N + 1) := Fin.ext (by simp; omega)
      rw [this]
      exact Fin.snoc_last (α := fun _ => ℂ) _ _
    · exact pad_of_le _ (by omega)

end StableAdams.ArithmeticFractureSquare.CircleJoin
