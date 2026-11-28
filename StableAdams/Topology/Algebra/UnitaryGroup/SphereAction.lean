module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transitive
public import StableAdams.Topology.Algebra.UnitaryGroup.TorusMonomialTopology
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.SimplexNullHomotopy
public import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unitary group acting on the unit sphere, and lifting of singular simplices

`U(ι)` acts on the right of the unit sphere `S(ℂ^ι) = {x | ⟪x, x⟫ = 1}` by `x · g = g⋆ x`.
For unit vectors `a, b` with `⟪a, b⟫ ≠ 0` the explicit unitary
`transport a b = λ • (H_b · H'_{λa + b})` (with the phase `λ = ⟪a, b⟫ / ‖⟪a, b⟫‖` and two rank-one
reflections) sends `a` to `b` and depends continuously on `(a, b)`.  Stepping along the
straight-line contraction of the simplex, every singular simplex `Δ^q → S(ℂ^ι)` lifts through the
orbit map of `e_{i₀}` (`sphere_lift`).
-/

noncomputable section

open Matrix CategoryTheory StableAdams.SectionedFibrationClassification Set

namespace StableAdams.ConnectiveComplexKTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The Hermitian product -/

/-- The Hermitian product `⟪a, b⟫ = ∑ conj aᵢ bᵢ`. -/
def hip (a b : ι → ℂ) : ℂ := star a ⬝ᵥ b

theorem hip_add_left (a a' b : ι → ℂ) : hip (a + a') b = hip a b + hip a' b := by
  simp only [hip, star_add, add_dotProduct]

theorem hip_add_right (a b b' : ι → ℂ) : hip a (b + b') = hip a b + hip a b' := by
  simp only [hip, dotProduct_add]

theorem hip_sub_right (a b b' : ι → ℂ) : hip a (b - b') = hip a b - hip a b' := by
  simp only [hip, dotProduct_sub]

theorem hip_neg_right (a b : ι → ℂ) : hip a (-b) = -hip a b := by
  simp only [hip, dotProduct_neg]

theorem hip_smul_left (k : ℂ) (a b : ι → ℂ) : hip (k • a) b = star k * hip a b := by
  simp only [hip, star_smul, smul_dotProduct, smul_eq_mul]

theorem hip_smul_right (k : ℂ) (a b : ι → ℂ) : hip a (k • b) = k * hip a b := by
  simp only [hip, dotProduct_smul, smul_eq_mul]

theorem star_hip (a b : ι → ℂ) : star (hip a b) = hip b a := by
  rw [hip, star_dotProduct, star_star]
  rfl

theorem continuous_hip : Continuous fun p : (ι → ℂ) × (ι → ℂ) => hip p.1 p.2 :=
  continuous_finsetSum _ fun i _ =>
    (continuous_star.comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)

theorem hip_mulVec_unitary {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) (x y : ι → ℂ) :
    hip (U *ᵥ x) (U *ᵥ y) = hip x y := by
  rw [hip, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem hU, one_mulVec]
  rfl

theorem hip_self_eq_sum (a : ι → ℂ) : hip a a = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  rw [hip, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem norm_le_one_of_hip {a : ι → ℂ} (ha : hip a a = 1) (i : ι) : ‖a i‖ ≤ 1 := by
  have hs : ∑ j, ‖a j‖ ^ 2 = 1 := by
    have := ha
    rw [hip_self_eq_sum] at this
    exact_mod_cast this
  have h2 : ‖a i‖ ^ 2 ≤ 1 :=
    hs ▸ Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- Nearby unit vectors have nonzero Hermitian product. -/
theorem hip_ne_zero_of_dist {a b : ι → ℂ} (ha : hip a a = 1)
    (hd : dist a b < 1 / (Fintype.card ι + 1)) : hip a b ≠ 0 := by
  intro h0
  have hsplit : hip a b = 1 + hip a (b - a) := by
    rw [hip_sub_right, ha]
    ring
  have hbound : ‖hip a (b - a)‖ ≤ Fintype.card ι * dist a b := by
    calc ‖hip a (b - a)‖ ≤ ∑ i, ‖star (a i) * (b - a) i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, dist a b := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_star]
          have h1 := norm_le_one_of_hip ha i
          have h2 : ‖(b - a) i‖ ≤ dist a b := by
            rw [dist_comm, dist_eq_norm]
            exact norm_le_pi_norm (b - a) i
          calc ‖a i‖ * ‖(b - a) i‖ ≤ 1 * dist a b :=
                mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = dist a b := one_mul _
      _ = Fintype.card ι * dist a b := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hlt : (Fintype.card ι : ℝ) * dist a b < 1 := by
    calc (Fintype.card ι : ℝ) * dist a b ≤ (Fintype.card ι + 1) * dist a b :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (Fintype.card ι + 1) * (1 / (Fintype.card ι + 1)) :=
          mul_lt_mul_of_pos_left hd (by linarith)
      _ = 1 := by field_simp
  have : hip a (b - a) = -1 := by
    rw [hsplit] at h0
    linear_combination h0
  rw [this, norm_neg, norm_one] at hbound
  linarith

/-! ### Rank-one unitaries -/

/-- `1 - κ v v⋆`. -/
def rk1 (κ : ℂ) (v : ι → ℂ) : Matrix ι ι ℂ := 1 - κ • vecMulVec v (star v)

theorem rk1_mulVec (κ : ℂ) (v x : ι → ℂ) : rk1 κ v *ᵥ x = x - (κ * hip v x) • v := by
  rw [rk1, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rfl

theorem star_rk1 {κ : ℂ} (hκ : star κ = κ) (v : ι → ℂ) : star (rk1 κ v) = rk1 κ v := by
  rw [rk1, star_sub, star_one, star_smul, hκ, star_eq_conjTranspose (vecMulVec v (star v)),
    conjTranspose_vecMulVec, star_star]

theorem rk1_mul_self {κ : ℂ} (v : ι → ℂ) (h : κ * κ * hip v v = κ + κ) :
    rk1 κ v * rk1 κ v = 1 := by
  have hP : vecMulVec v (star v) * vecMulVec v (star v) = hip v v • vecMulVec v (star v) := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
    rfl
  rw [rk1, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hP, smul_smul,
    h]
  module

theorem rk1_mem_unitary {κ : ℂ} (hκ : star κ = κ) (v : ι → ℂ) (h : κ * κ * hip v v = κ + κ) :
    rk1 κ v ∈ unitary (Matrix ι ι ℂ) :=
  Unitary.mem_iff.2 ⟨by rw [star_rk1 hκ, rk1_mul_self v h], by rw [star_rk1 hκ, rk1_mul_self v h]⟩

theorem smul_mem_unitary {p : ℂ} (hp : star p * p = 1) {W : Matrix ι ι ℂ}
    (hW : W ∈ unitary (Matrix ι ι ℂ)) : p • W ∈ unitary (Matrix ι ι ℂ) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, hp, Unitary.star_mul_self_of_mem hW, one_smul]
  · rw [star_smul, smul_mul_smul_comm, mul_comm, hp, Unitary.mul_star_self_of_mem hW, one_smul]

/-! ### The local transport -/

/-- The phase `⟪a, b⟫ / ‖⟪a, b⟫‖`. -/
def phase (a b : ι → ℂ) : ℂ := hip a b / (‖hip a b‖ : ℂ)

/-- The unitary `λ • (H_b · H'_{λ a + b})` sending `a` to `b`. -/
def transport (a b : ι → ℂ) : Matrix ι ι ℂ :=
  phase a b • (rk1 2 b * rk1 (1 / (1 + (‖hip a b‖ : ℂ))) (phase a b • a + b))

section Transport

variable {a b : ι → ℂ} (ha : hip a a = 1) (hb : hip b b = 1) (hc : hip a b ≠ 0)

include hc in
theorem norm_hip_ne_zero : (‖hip a b‖ : ℂ) ≠ 0 := by
  exact_mod_cast norm_ne_zero_iff.2 hc

include hc in
theorem star_phase_mul : star (phase a b) * phase a b = 1 := by
  have hn := norm_hip_ne_zero hc
  rw [phase, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← sq]
  exact div_self (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hc))

include hc in
theorem star_phase_mul_hip : star (phase a b) * hip a b = (‖hip a b‖ : ℂ) := by
  have hn := norm_hip_ne_zero hc
  rw [phase, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
    Complex.conj_mul']
  field_simp

theorem one_add_norm_ne_zero (z : ℂ) : (1 + (‖z‖ : ℂ)) ≠ 0 := by
  have : (0 : ℝ) < 1 + ‖z‖ := by positivity
  exact_mod_cast this.ne'

include ha hb hc in
theorem transport_mulVec : transport a b *ᵥ a = b := by
  have hp := star_phase_mul hc
  have hph := star_phase_mul_hip hc
  set r : ℂ := (‖hip a b‖ : ℂ)
  set a' := phase a b • a
  have haa : hip a' a' = 1 := by
    rw [hip_smul_left, hip_smul_right, ha, mul_one, hp]
  have hab : hip a' b = r := by rw [hip_smul_left, hph]
  have hba : hip b a' = r := by
    rw [← star_hip, hab, Complex.star_def, Complex.conj_ofReal]
  have hva : hip (a' + b) a' = 1 + r := by rw [hip_add_left, haa, hba]
  have hr := one_add_norm_ne_zero (hip a b)
  have h1 : rk1 (1 / (1 + r)) (a' + b) *ᵥ a' = -b := by
    rw [rk1_mulVec, hva, one_div_mul_cancel hr, one_smul]
    abel
  rw [transport, smul_mulVec, ← mulVec_smul, ← mulVec_mulVec, h1, rk1_mulVec, hip_neg_right, hb]
  module

include ha hb hc in
theorem transport_mem_unitary : transport a b ∈ unitary (Matrix ι ι ℂ) := by
  have hp := star_phase_mul hc
  have hph := star_phase_mul_hip hc
  set r : ℂ := (‖hip a b‖ : ℂ)
  set a' := phase a b • a
  have haa : hip a' a' = 1 := by
    rw [hip_smul_left, hip_smul_right, ha, mul_one, hp]
  have hab : hip a' b = r := by rw [hip_smul_left, hph]
  have hba : hip b a' = r := by
    rw [← star_hip, hab, Complex.star_def, Complex.conj_ofReal]
  have hvv : hip (a' + b) (a' + b) = 2 * (1 + r) := by
    rw [hip_add_left, hip_add_right, hip_add_right, haa, hab, hba, hb]
    ring
  have hr := one_add_norm_ne_zero (hip a b)
  refine smul_mem_unitary hp (Submonoid.mul_mem _ ?_ ?_)
  · refine rk1_mem_unitary ?_ b ?_
    · exact star_ofNat 2
    · rw [hb]; norm_num
  · refine rk1_mem_unitary ?_ _ ?_
    · rw [star_div₀, star_one, star_add, star_one, Complex.star_def, Complex.conj_ofReal]
    · rw [hvv]
      field_simp
      ring

end Transport

theorem continuous_transport_comp {Y : Type*} [TopologicalSpace Y] {f g : Y → ι → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hc : ∀ y, hip (f y) (g y) ≠ 0) :
    Continuous fun y => transport (f y) (g y) := by
  have hh : Continuous fun y => hip (f y) (g y) := continuous_hip.comp (hf.prodMk hg)
  have hn : Continuous fun y => ((‖hip (f y) (g y)‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_norm.comp hh)
  have hph : Continuous fun y => phase (f y) (g y) :=
    hh.div hn fun y => norm_hip_ne_zero (hc y)
  have hκ : Continuous fun y => 1 / (1 + ((‖hip (f y) (g y)‖ : ℝ) : ℂ)) :=
    continuous_const.div (continuous_const.add hn) fun y => one_add_norm_ne_zero _
  have hrk : ∀ {κ : Y → ℂ} {v : Y → ι → ℂ}, Continuous κ → Continuous v →
      Continuous fun y => rk1 (κ y) (v y) := fun hκ hv =>
    continuous_const.sub (hκ.smul (hv.matrix_vecMulVec (continuous_star.comp hv)))
  exact hph.smul ((hrk continuous_const hg).mul (hrk hκ ((hph.smul hf).add hg)))

/-! ### The unit sphere and the action of the unitary group -/

/-- The unit sphere `S(ℂ^ι)`. -/
abbrev USphere (ι : Type) [Fintype ι] : Type := {x : ι → ℂ // hip x x = 1}

/-- `x · g = g⋆ x`. -/
def sphereAct (x : USphere ι) (g : UG ι) : USphere ι :=
  ⟨star (g : Matrix ι ι ℂ) *ᵥ x.1, by
    rw [hip_mulVec_unitary (Unitary.star_mem g.2), x.2]⟩

theorem continuous_sphereAct : Continuous fun p : USphere ι × UG ι => sphereAct p.1 p.2 :=
  ((continuous_star.comp (continuous_subtype_val.comp continuous_snd)).matrix_mulVec
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

/-- The action of `U(ι)` on the unit sphere, as CGWH action data. -/
def sphereAction : ContRightAction (USphere ι) (UG ι) where
  act := sphereAct
  act_one x := by
    apply Subtype.ext
    change star (1 : Matrix ι ι ℂ) *ᵥ x.1 = x.1
    rw [star_one, one_mulVec]
  act_mul x g h := by
    apply Subtype.ext
    change star ((g : Matrix ι ι ℂ) * (h : Matrix ι ι ℂ)) *ᵥ x.1 =
      star (h : Matrix ι ι ℂ) *ᵥ (star (g : Matrix ι ι ℂ) *ᵥ x.1)
    rw [star_mul, mulVec_mulVec]
  cgX := (StableAdams.PolarDeformationRetraction.cgwhWitness_of_sequential_t2.{0, 0} (USphere ι)).compactly_generated
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction (UG ι)).continuous_mul
  continuous_act := continuous_sphereAct.comp continuous_kspace_val

/-- The base point `e_{i₀}`. -/
def basePt (i₀ : ι) : USphere ι :=
  ⟨Pi.single i₀ 1, by rw [hip, dotProduct_single, mul_one, Pi.star_apply, Pi.single_eq_same, star_one]⟩

/-- The stabilizer of `e_{i₀}`. -/
def sphereStab (i₀ : ι) : Subgroup (UG ι) where
  carrier := {g | star (g : Matrix ι ι ℂ) *ᵥ Pi.single i₀ 1 = Pi.single i₀ 1}
  mul_mem' {g h} hg hh := by
    change star ((g : Matrix ι ι ℂ) * (h : Matrix ι ι ℂ)) *ᵥ _ = _
    rw [star_mul, ← mulVec_mulVec, hg, hh]
  one_mem' := by
    change star (1 : Matrix ι ι ℂ) *ᵥ _ = _
    rw [star_one, one_mulVec]
  inv_mem' {g} hg := by
    change star (star (g : Matrix ι ι ℂ)) *ᵥ _ = _
    rw [star_star]
    conv_lhs => rw [← hg]
    rw [mulVec_mulVec, Unitary.mul_star_self_of_mem g.2, one_mulVec]

theorem sphereAction_stab (i₀ : ι) (g : UG ι) :
    (sphereAction (ι := ι)).act (basePt i₀) g = basePt i₀ ↔ g ∈ sphereStab i₀ :=
  Subtype.ext_iff

/-! ### Lifting singular simplices -/

/-- Every unit vector is `M e_{i₀}` for a unitary `M`. -/
theorem exists_unitary_mulVec_eq (i₀ : ι) (y : USphere ι) :
    ∃ M ∈ unitary (Matrix ι ι ℂ), M *ᵥ (basePt i₀).1 = y.1 := by
  have he := (basePt i₀).2
  by_cases h : hip (basePt i₀).1 y.1 = 0
  · set k : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hk : star k * k = 1 / 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hk0 : k ≠ 0 := by
      have : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      exact Complex.ofReal_ne_zero.2 this
    set z : ι → ℂ := k • ((basePt i₀).1 + y.1)
    have hyx : hip y.1 (basePt i₀).1 = 0 := by rw [← star_hip, h, star_zero]
    have hz : hip z z = 1 := by
      rw [hip_smul_left, hip_smul_right, hip_add_left, hip_add_right, hip_add_right, he, h, hyx, y.2]
      linear_combination 2 * hk
    have hez : hip (basePt i₀).1 z ≠ 0 := by
      rw [hip_smul_right, hip_add_right, he, h, add_zero, mul_one]
      exact hk0
    have hzy : hip z y.1 ≠ 0 := by
      rw [hip_smul_left, hip_add_left, h, y.2, zero_add, mul_one]
      exact star_ne_zero.2 hk0
    refine ⟨transport z y.1 * transport (basePt i₀).1 z,
      Submonoid.mul_mem _ (transport_mem_unitary hz y.2 hzy) (transport_mem_unitary he hz hez), ?_⟩
    rw [← mulVec_mulVec, transport_mulVec he hz hez, transport_mulVec hz y.2 hzy]
  · exact ⟨_, transport_mem_unitary he y.2 h, transport_mulVec he y.2 h⟩

/-- **Simplex lifting**: every singular simplex of the sphere lifts through the orbit map of
`e_{i₀}`. -/
theorem sphere_lift (i₀ : ι) (q : ℕ) (τ : C(Simp q, USphere ι)) :
    ∃ γ : C(Simp q, UG ι), ∀ t, (sphereAction (ι := ι)).act (basePt i₀) (γ t) = τ t := by
  -- the homotopy `F (u, t) = τ ((1 - u) e₀ + u t)` on the compact space `[0, 1] × Δ^q`
  let F : unitInterval × Simp q → ι → ℂ := fun p => (τ (simplexContr (p.1 : ℝ) p.2)).1
  have hF : Continuous F := continuous_subtype_val.comp (τ.continuous.comp
    (Continuous.comp (g := fun p : ℝ × Simp q => simplexContr p.1 p.2)
      (f := fun p : unitInterval × Simp q => ((p.1 : ℝ), p.2)) continuous_simplexContr
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have huc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuous_iff.1 huc (1 / (Fintype.card ι + 1))
    (by positivity)
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := by positivity
  let u : ℕ → unitInterval := Set.Icc.addNSMul zero_le_one δ'
  obtain ⟨m, hm⟩ := Set.Icc.addNSMul_eq_right (zero_le_one' ℝ) hδ'
  have hu : ∀ k, dist (u k) (u (k + 1)) < δ := fun k => by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    calc |((u (k + 1) : unitInterval) : ℝ) - u k| ≤ |(0 + (k + 1) • δ') - (0 + k • δ')| :=
          Set.abs_projIcc_sub_projIcc _
      _ = δ' := by
          rw [add_sub_add_comm, sub_self, zero_add, succ_nsmul', add_sub_cancel_right]
          exact abs_of_pos hδ'
      _ < δ := by simp only [δ']; linarith
  -- the stages `τ_k t = F (u k, t)`
  have hstage : ∀ k, ∃ M : C(Simp q, Matrix ι ι ℂ), ∀ t,
      M t ∈ unitary (Matrix ι ι ℂ) ∧ M t *ᵥ (basePt i₀).1 = F (u k, t) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨M₀, hM₀, hM₀e⟩ := exists_unitary_mulVec_eq i₀ (τ (stdSimplex.vertex (S := ℝ) 0))
      refine ⟨ContinuousMap.const _ M₀, fun t => ⟨hM₀, ?_⟩⟩
      change M₀ *ᵥ _ = (τ (simplexContr ((u 0 : unitInterval) : ℝ) t)).1
      rw [show ((u 0 : unitInterval) : ℝ) = 0 from Set.Icc.addNSMul_zero _,
        simplexContr_zero]
      exact hM₀e
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      have hc : ∀ t, hip (F (u k, t)) (F (u (k + 1), t)) ≠ 0 := fun t => by
        refine hip_ne_zero_of_dist (τ _).2 (hδF ?_)
        rw [Prod.dist_eq, dist_self]
        exact max_lt (hu k) hδ
      have hcont : ∀ j, Continuous fun t => F (u j, t) := fun j =>
        hF.comp (continuous_const.prodMk continuous_id)
      refine ⟨⟨fun t => transport (F (u k, t)) (F (u (k + 1), t)) * M t,
        (continuous_transport_comp (hcont k) (hcont (k + 1)) hc).mul M.continuous⟩, fun t => ?_⟩
      refine ⟨Submonoid.mul_mem _ (transport_mem_unitary (τ _).2 (τ _).2 (hc t)) (hM t).1, ?_⟩
      change (transport _ _ * M t) *ᵥ _ = _
      rw [← mulVec_mulVec, (hM t).2, transport_mulVec (τ _).2 (τ _).2 (hc t)]
  obtain ⟨M, hM⟩ := hstage m
  refine ⟨⟨fun t => ⟨star (M t), Unitary.star_mem (hM t).1⟩,
    (continuous_star.comp M.continuous).subtype_mk _⟩, fun t => Subtype.ext ?_⟩
  change star (star (M t)) *ᵥ (basePt i₀).1 = (τ t).1
  rw [star_star, (hM t).2]
  change (τ (simplexContr ((u m : unitInterval) : ℝ) t)).1 = (τ t).1
  rw [show ((u m : unitInterval) : ℝ) = 1 from hm m le_rfl, simplexContr_one]

/-- **Transitive Shapiro for the sphere**: the map `B_sing (Stab e_{i₀}) ⟶ B(U(ι), S(ℂ^ι))`
induced by the stabilizer at `e_{i₀}` is a rational homology isomorphism. -/
theorem quasiIso_sphereStabIncl (i₀ : ι) :
    QuasiIso (SSet.chainComplexMap
      (stabFunctor sphereAction (basePt i₀) (sphereStab i₀) (sphereAction_stab i₀)).singNerveMap
        ratCoeff) :=
  quasiIso_stabIncl sphereAction continuous_sphereAct (basePt i₀) (sphereStab i₀)
    (sphereAction_stab i₀) (fun q τ => sphere_lift i₀ q τ)

end StableAdams.ConnectiveComplexKTheory
