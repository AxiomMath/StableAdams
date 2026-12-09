module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic
public import StableAdams.RingTheory.Localization.Int.AtPrime
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The arithmetic fracture square of abelian groups

Algebraic input of `proof-arithmetic-fracture-nilpotent-spaces` (Bousfield–Kan VI.8): the square of
rings

    ℤ_(p) ──→ ℚ
      │        │
      ↓        ↓
     ℤ_p ──→ ℚ_p

is a pullback with `ℚ ⊕ ℤ_p → ℚ_p`, `(q, z) ↦ q - z`, surjective (`ring_exact`, `ring_sub_surjective`),
`ℤ_p ⊗ ℚ ≅ ℚ_p` (`mulTensor_bijective`), and for **every** abelian group `A` the tensored square

    A ⊗ ℤ_(p) ──→ A ⊗ ℚ
        │             │ a ⊗ q ↦ (a ⊗ 1) ⊗ q
        ↓             ↓
    A ⊗ ℤ_p ──→ (A ⊗ ℤ_p) ⊗ ℚ,      y ↦ y ⊗ 1

is a pullback of abelian groups (`fracture_injective`, `fracture_range`), since `ℚ_p` is a flat
(torsion-free) `ℤ`-module.  No finiteness hypothesis on `A` is needed.
-/

open TensorProduct

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ArithmeticFracture

variable (p : ℕ) [hp : Fact p.Prime]

attribute [local instance high] TensorProduct.instModule

/-! ### The ring maps out of `ℤ_(p)` -/

theorem primeCompl_iff (s : ℤ) : s ∈ (PLocal.P p).primeCompl ↔ ¬ (p : ℤ) ∣ s := by
  change s ∉ Ideal.span {(p : ℤ)} ↔ _
  rw [Ideal.mem_span_singleton]

theorem isUnit_rat_of_primeCompl (s : (PLocal.P p).primeCompl) : IsUnit (algebraMap ℤ ℚ s) := by
  refine isUnit_iff_ne_zero.2 ?_
  intro h
  have h0 : (s : ℤ) = 0 := by simpa using h
  have := (primeCompl_iff p s).1 s.2
  rw [h0] at this
  exact this (dvd_zero _)

theorem isUnit_padicInt_of_primeCompl (s : (PLocal.P p).primeCompl) :
    IsUnit (algebraMap ℤ ℤ_[p] s) := by
  rw [PadicInt.isUnit_iff]
  have hs := (primeCompl_iff p s).1 s.2
  have hle : ‖((s : ℤ) : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd ((PadicInt.norm_int_lt_one_iff_dvd _).1 hlt) hs
  · simpa using heq

/-- `ℤ_(p) → ℚ`. -/
def toRat : PLocal.R p →+* ℚ :=
  IsLocalization.lift (M := (PLocal.P p).primeCompl) (isUnit_rat_of_primeCompl p)

/-- `ℤ_(p) → ℤ_p`. -/
def toZp : PLocal.R p →+* ℤ_[p] :=
  IsLocalization.lift (M := (PLocal.P p).primeCompl) (isUnit_padicInt_of_primeCompl p)

/-- The ring square commutes in `ℚ_p`. -/
theorem square_commutes (r : PLocal.R p) : ((toRat p r : ℚ) : ℚ_[p]) = (toZp p r : ℚ_[p]) := by
  have := IsLocalization.ringHom_ext (M := (PLocal.P p).primeCompl)
    (j := (Rat.castHom ℚ_[p]).comp (toRat p))
    (k := (PadicInt.Coe.ringHom (p := p)).comp (toZp p)) (by ext n; simp)
  exact congrArg (· r) this

theorem toRat_mk' (a : ℤ) (s : (PLocal.P p).primeCompl) :
    toRat p (IsLocalization.mk' (PLocal.R p) a s) = (a : ℚ) / (s : ℤ) := by
  have hs : ((s : ℤ) : ℚ) ≠ 0 := by
    have := (isUnit_rat_of_primeCompl p s).ne_zero; simpa using this
  rw [toRat, IsLocalization.lift_mk'_spec]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp

theorem toRat_injective : Function.Injective (toRat p) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (PLocal.P p).primeCompl r
  rw [toRat_mk'] at hr
  have hs : ((s : ℤ) : ℚ) ≠ 0 := by
    have := (isUnit_rat_of_primeCompl p s).ne_zero; simpa using this
  have ha : (a : ℚ) = 0 := by
    rcases div_eq_zero_iff.1 hr with h | h
    · exact h
    · exact absurd h hs
  have : a = 0 := by exact_mod_cast ha
  subst this
  exact IsLocalization.mk'_zero _

/-! ### The pullback square of rings -/

/-- **`ℤ_(p) = ℚ ∩ ℤ_p` inside `ℚ_p`.** -/
theorem ring_pullback (q : ℚ) (z : ℤ_[p]) (h : (q : ℚ_[p]) = (z : ℚ_[p])) :
    ∃ r : PLocal.R p, toRat p r = q ∧ toZp p r = z := by
  have hq : ‖(q : ℚ_[p])‖ ≤ 1 := by rw [h]; exact z.2
  have hu := PadicInt.isUnit_den q hq
  have hden : ¬ (p : ℤ) ∣ (q.den : ℤ) := by
    intro hd
    have : ‖((q.den : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).2 hd
    rw [PadicInt.isUnit_iff] at hu
    simp only [Int.cast_natCast] at this
    exact absurd hu this.ne
  let s : (PLocal.P p).primeCompl := ⟨q.den, (primeCompl_iff p _).2 hden⟩
  refine ⟨IsLocalization.mk' (PLocal.R p) q.num s, ?_, ?_⟩
  · rw [toRat_mk']
    exact_mod_cast Rat.num_div_den q
  · apply PadicInt.ext
    rw [← square_commutes, toRat_mk', ← h]
    have : ((q.num : ℚ) / ((s : ℤ) : ℚ)) = q := by
      change (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q
      exact_mod_cast Rat.num_div_den q
    rw [this]

/-- **`ℚ + ℤ_p = ℚ_p`.** -/
theorem ring_sub_surjective (x : ℚ_[p]) : ∃ (q : ℚ) (z : ℤ_[p]), (q : ℚ_[p]) - z = x := by
  obtain ⟨q, hq⟩ := Padic.rat_dense p x zero_lt_one
  refine ⟨q, ⟨(q : ℚ_[p]) - x, ?_⟩, ?_⟩
  · change ‖(q : ℚ_[p]) - x‖ ≤ 1
    rw [norm_sub_rev]; exact hq.le
  · simp

/-! ### The exact sequence `0 → ℤ_(p) → ℚ × ℤ_p → ℚ_p → 0` -/

/-- `ℤ_(p) → ℚ × ℤ_p`. -/
def fIn : PLocal.R p →ₗ[ℤ] ℚ × ℤ_[p] :=
  LinearMap.prod (toRat p).toAddMonoidHom.toIntLinearMap (toZp p).toAddMonoidHom.toIntLinearMap

/-- `ℚ × ℤ_p → ℚ_p`, `(q, z) ↦ q - z`. -/
def gOut : ℚ × ℤ_[p] →ₗ[ℤ] ℚ_[p] :=
  (Rat.castHom ℚ_[p]).toAddMonoidHom.toIntLinearMap.coprod
    (-(PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toIntLinearMap)

@[simp] theorem fIn_apply (r : PLocal.R p) : fIn p r = (toRat p r, toZp p r) := rfl

@[simp] theorem gOut_apply (x : ℚ × ℤ_[p]) : gOut p x = (x.1 : ℚ_[p]) - (x.2 : ℚ_[p]) := by
  simp [gOut, sub_eq_add_neg]

theorem fIn_injective : Function.Injective (fIn p) := fun _ _ h =>
  toRat_injective p (congrArg Prod.fst h)

theorem gOut_surjective : Function.Surjective (gOut p) := fun x => by
  obtain ⟨q, z, h⟩ := ring_sub_surjective p x
  exact ⟨(q, z), by simpa using h⟩

theorem ring_exact : Function.Exact (fIn p) (gOut p) := by
  intro x
  constructor
  · intro h
    rw [gOut_apply, sub_eq_zero] at h
    obtain ⟨r, h1, h2⟩ := ring_pullback p x.1 x.2 h
    exact ⟨r, by rw [fIn_apply, h1, h2]⟩
  · rintro ⟨r, rfl⟩
    rw [fIn_apply, gOut_apply, sub_eq_zero]
    exact square_commutes p r

instance : Module.IsTorsionFree ℤ ℚ_[p] := by
  refine ⟨fun r hr => ?_⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  intro x y hxy
  simp only [zsmul_eq_mul] at hxy
  exact mul_left_cancel₀ (by exact_mod_cast hr0) hxy

instance : Module.Flat ℤ ℚ_[p] := inferInstance

/-! ### `ℤ_p ⊗ ℚ ≅ ℚ_p` -/

/-- `ℤ_p ⊗ ℚ → ℚ_p`, `z ⊗ q ↦ z q`. -/
def mulTensor : ℤ_[p] ⊗[ℤ] ℚ →ₗ[ℤ] ℚ_[p] :=
  TensorProduct.lift
    { toFun := fun z => ((LinearMap.mulLeft ℤ (z : ℚ_[p])).comp
        (Rat.castHom ℚ_[p]).toAddMonoidHom.toIntLinearMap)
      map_add' := fun z z' => by ext q; simp [add_mul]
      map_smul' := fun n z => by ext q; simp }

@[simp]
theorem mulTensor_tmul (z : ℤ_[p]) (q : ℚ) : mulTensor p (z ⊗ₜ q) = (z : ℚ_[p]) * q := rfl

theorem exists_tmul_inv (t : ℤ_[p] ⊗[ℤ] ℚ) :
    ∃ (z : ℤ_[p]) (n : ℕ), 0 < n ∧ t = z ⊗ₜ ((n : ℚ)⁻¹) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 1, one_pos, by simp⟩
  | tmul z q =>
    refine ⟨q.num • z, q.den, q.den_pos, ?_⟩
    rw [TensorProduct.smul_tmul]
    congr 1
    rw [zsmul_eq_mul]
    nth_rw 1 [← Rat.num_div_den q]
    rw [div_eq_mul_inv]
  | add x y hx hy =>
    obtain ⟨z, n, hn, rfl⟩ := hx
    obtain ⟨z', m, hm, rfl⟩ := hy
    refine ⟨m • z + n • z', n * m, Nat.mul_pos hn hm, ?_⟩
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    congr 2
    · rw [nsmul_eq_mul]; push_cast
      field_simp
    · rw [nsmul_eq_mul]; push_cast
      field_simp

theorem mulTensor_bijective : Function.Bijective (mulTensor p) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
    obtain ⟨z, n, hn, rfl⟩ := exists_tmul_inv p t
    rw [mulTensor_tmul] at ht
    have hn' : ((n : ℚ)⁻¹ : ℚ) ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
    have : (z : ℚ_[p]) = 0 := by
      rcases mul_eq_zero.1 ht with h | h
      · exact h
      · exact absurd (by exact_mod_cast h) hn'
    have hz : z = 0 := PadicInt.ext (by simpa using this)
    rw [hz, TensorProduct.zero_tmul]
  · intro x
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖x * (p : ℚ_[p]) ^ k‖ ≤ 1 := by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ hp1
      refine ⟨k, ?_⟩
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact hk.le
    let z : ℤ_[p] := ⟨x * (p : ℚ_[p]) ^ k, hk⟩
    refine ⟨z ⊗ₜ (((p : ℚ) ^ k)⁻¹), ?_⟩
    rw [mulTensor_tmul]
    change (x * (p : ℚ_[p]) ^ k) * ((((p : ℚ) ^ k)⁻¹ : ℚ) : ℚ_[p]) = x
    have hpk : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    push_cast
    field_simp

/-! ### The tensored square -/

section Tensor

variable (A : Type*) [AddCommGroup A]

/-- `A ⊗ ℤ_(p) → A ⊗ ℚ`. -/
abbrev tRat : A ⊗[ℤ] PLocal.R p →ₗ[ℤ] A ⊗[ℤ] ℚ :=
  (toRat p).toAddMonoidHom.toIntLinearMap.lTensor A

/-- `A ⊗ ℤ_(p) → A ⊗ ℤ_p`. -/
abbrev tZp : A ⊗[ℤ] PLocal.R p →ₗ[ℤ] A ⊗[ℤ] ℤ_[p] :=
  (toZp p).toAddMonoidHom.toIntLinearMap.lTensor A

/-- `A ⊗ ℚ → (A ⊗ ℤ_p) ⊗ ℚ`, `a ⊗ q ↦ (a ⊗ 1) ⊗ q`. -/
def alpha : A ⊗[ℤ] ℚ →ₗ[ℤ] (A ⊗[ℤ] ℤ_[p]) ⊗[ℤ] ℚ :=
  ((TensorProduct.mk ℤ A ℤ_[p]).flip 1).rTensor ℚ

/-- `A ⊗ ℤ_p → (A ⊗ ℤ_p) ⊗ ℚ`, `y ↦ y ⊗ 1`. -/
def beta : A ⊗[ℤ] ℤ_[p] →ₗ[ℤ] (A ⊗[ℤ] ℤ_[p]) ⊗[ℤ] ℚ :=
  (TensorProduct.mk ℤ (A ⊗[ℤ] ℤ_[p]) ℚ).flip 1

@[simp] theorem alpha_tmul (a : A) (q : ℚ) : alpha p A (a ⊗ₜ q) = (a ⊗ₜ 1) ⊗ₜ q := rfl

@[simp] theorem beta_apply (y : A ⊗[ℤ] ℤ_[p]) : beta p A y = y ⊗ₜ 1 := rfl

/-- `(A ⊗ ℤ_p) ⊗ ℚ ≅ A ⊗ ℚ_p`. -/
def nu : (A ⊗[ℤ] ℤ_[p]) ⊗[ℤ] ℚ →ₗ[ℤ] A ⊗[ℤ] ℚ_[p] :=
  (mulTensor p).lTensor A ∘ₗ (TensorProduct.assoc ℤ A ℤ_[p] ℚ).toLinearMap

theorem nu_apply (x : (A ⊗[ℤ] ℤ_[p]) ⊗[ℤ] ℚ) :
    nu p A x = (mulTensor p).lTensor A (TensorProduct.assoc ℤ A ℤ_[p] ℚ x) := rfl

theorem nu_injective : Function.Injective (nu p A) := by
  have : Function.Injective ((mulTensor p).lTensor A) := by
    let e := LinearEquiv.ofBijective (mulTensor p) (mulTensor_bijective p)
    have : (mulTensor p).lTensor A = (e.lTensor A).toLinearMap := by
      ext a z; rfl
    rw [this]; exact (e.lTensor A).injective
  exact this.comp (TensorProduct.assoc ℤ A ℤ_[p] ℚ).injective

theorem nu_alpha (x : A ⊗[ℤ] ℚ) :
    nu p A (alpha p A x) = (Rat.castHom ℚ_[p]).toAddMonoidHom.toIntLinearMap.lTensor A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a q =>
    rw [alpha_tmul, nu_apply, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, mulTensor_tmul]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem nu_beta (y : A ⊗[ℤ] ℤ_[p]) :
    nu p A (beta p A y) =
      (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toIntLinearMap.lTensor A y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    rw [beta_apply, nu_apply, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, mulTensor_tmul]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The combined map `A ⊗ ℤ_(p) → (A ⊗ ℚ) × (A ⊗ ℤ_p)`. -/
def fracMap : A ⊗[ℤ] PLocal.R p →ₗ[ℤ] (A ⊗[ℤ] ℚ) × (A ⊗[ℤ] ℤ_[p]) :=
  LinearMap.prod (tRat p A) (tZp p A)

@[simp] theorem fracMap_apply (x : A ⊗[ℤ] PLocal.R p) :
    fracMap p A x = (tRat p A x, tZp p A x) := rfl

theorem prodRight_lTensor_fIn (w : A ⊗[ℤ] PLocal.R p) :
    TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p] ((fIn p).lTensor A w) = fracMap p A w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a r => exact Prod.ext rfl rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- **Injectivity** of `A ⊗ ℤ_(p) → (A ⊗ ℚ) × (A ⊗ ℤ_p)`, for every abelian group `A`. -/
theorem fracture_injective : Function.Injective (fracMap p A) := by
  have : ⇑(fracMap p A) = TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p] ∘ (fIn p).lTensor A :=
    funext fun w => (prodRight_lTensor_fIn p A w).symm
  rw [this]
  exact (TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p]).injective.comp
    (LinearMap.lTensor_injective_of_exact_of_flat (gOut p) (gOut_surjective p) (fIn p)
      (fIn_injective p) (ring_exact p) A)

theorem lTensor_gOut_inl (x : A ⊗[ℤ] ℚ) :
    (gOut p).lTensor A ((TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p]).symm (x, 0)) =
      (Rat.castHom ℚ_[p]).toAddMonoidHom.toIntLinearMap.lTensor A x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [Prod.mk_zero_zero, map_zero, map_zero, map_zero]
  | tmul a q =>
    have : ((a ⊗ₜ q : A ⊗[ℤ] ℚ), (0 : A ⊗[ℤ] ℤ_[p])) =
        TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p] (a ⊗ₜ (q, 0)) := by simp
    rw [this, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      gOut_apply]
    simp
  | add x y hx hy =>
    have : ((x + y : A ⊗[ℤ] ℚ), (0 : A ⊗[ℤ] ℤ_[p])) = (x, 0) + (y, 0) := by simp
    rw [this, map_add, map_add, hx, hy, map_add]

theorem lTensor_gOut_inr (y : A ⊗[ℤ] ℤ_[p]) :
    (gOut p).lTensor A ((TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p]).symm (0, y)) =
      -(PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toIntLinearMap.lTensor A y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [Prod.mk_zero_zero, map_zero, map_zero, map_zero, neg_zero]
  | tmul a z =>
    have : ((0 : A ⊗[ℤ] ℚ), (a ⊗ₜ z : A ⊗[ℤ] ℤ_[p])) =
        TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p] (a ⊗ₜ (0, z)) := by simp
    rw [this, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      gOut_apply]
    simp only [Rat.cast_zero, zero_sub]
    rw [TensorProduct.tmul_neg]; rfl
  | add x y hx hy =>
    have : ((0 : A ⊗[ℤ] ℚ), (x + y : A ⊗[ℤ] ℤ_[p])) = (0, x) + (0, y) := by simp
    rw [this, map_add, map_add, hx, hy, map_add, neg_add]

theorem lTensor_gOut_prodRight (x : A ⊗[ℤ] ℚ) (y : A ⊗[ℤ] ℤ_[p]) :
    (gOut p).lTensor A ((TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p]).symm (x, y)) =
      (Rat.castHom ℚ_[p]).toAddMonoidHom.toIntLinearMap.lTensor A x -
        (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toIntLinearMap.lTensor A y := by
  have : (x, y) = (x, (0 : A ⊗[ℤ] ℤ_[p])) + ((0 : A ⊗[ℤ] ℚ), y) := by simp
  rw [this, map_add, map_add, lTensor_gOut_inl, lTensor_gOut_inr, sub_eq_add_neg]

/-- **The pullback property**: `(x, y) ∈ (A ⊗ ℚ) × (A ⊗ ℤ_p)` comes from `A ⊗ ℤ_(p)` iff
`(a ⊗ 1) ⊗ q`-image of `x` equals `y ⊗ 1` in `(A ⊗ ℤ_p) ⊗ ℚ`. -/
theorem fracture_range (x : A ⊗[ℤ] ℚ) (y : A ⊗[ℤ] ℤ_[p]) :
    (∃ w, fracMap p A w = (x, y)) ↔ alpha p A x = beta p A y := by
  have hex := lTensor_exact A (ring_exact p) (gOut_surjective p)
  have key : alpha p A x = beta p A y ↔
      (gOut p).lTensor A ((TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p]).symm (x, y)) = 0 := by
    rw [lTensor_gOut_prodRight, sub_eq_zero, ← nu_alpha, ← nu_beta]
    exact (nu_injective p A).eq_iff.symm
  rw [key, hex]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [← prodRight_lTensor_fIn] at hw
    rw [← hw, LinearEquiv.symm_apply_apply]
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [← prodRight_lTensor_fIn, hw, LinearEquiv.apply_symm_apply]

/-- An additive isomorphism out of `A ⊗ ℤ_p`, as a `ℤ`-linear one. -/
def toLin {M : Type*} [AddCommGroup M] (v : A ⊗[ℤ] ℤ_[p] ≃+ M) : A ⊗[ℤ] ℤ_[p] ≃ₗ[ℤ] M where
  toFun := v
  invFun := v.symm
  left_inv := v.left_inv
  right_inv := v.right_inv
  map_add' := map_add v
  map_smul' n x := by
    have := map_intCast_smul v.toAddMonoidHom ℤ ℤ n x
    simp only [Int.cast_id] at this
    exact this

/-- Transport of `(A ⊗ ℤ_p) ⊗ ℚ` along an additive isomorphism `A ⊗ ℤ_p ≅ M`. -/
def psiMap {M : Type*} [AddCommGroup M] (v : A ⊗[ℤ] ℤ_[p] ≃+ M) :
    (A ⊗[ℤ] ℤ_[p]) ⊗[ℤ] ℚ ≃+ M ⊗[ℤ] ℚ :=
  (LinearEquiv.rTensor ℚ (toLin p A v)).toAddEquiv

@[simp]
theorem psiMap_tmul {M : Type*} [AddCommGroup M] (v : A ⊗[ℤ] ℤ_[p] ≃+ M) (y : A ⊗[ℤ] ℤ_[p])
    (q : ℚ) : psiMap p A v (y ⊗ₜ q) = v y ⊗ₜ q := rfl

/-- **Surjectivity**: `(A ⊗ ℚ) × (A ⊗ ℤ_p) → (A ⊗ ℤ_p) ⊗ ℚ`, `(x, y) ↦ α x + β y`, is onto. -/
theorem fracture_surjective (t : (A ⊗[ℤ] ℤ_[p]) ⊗[ℤ] ℚ) :
    ∃ (x : A ⊗[ℤ] ℚ) (y : A ⊗[ℤ] ℤ_[p]), alpha p A x + beta p A y = t := by
  obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective A (gOut_surjective p) (nu p A t)
  obtain ⟨⟨x, y⟩, rfl⟩ := (TensorProduct.prodRight ℤ ℤ A ℚ ℤ_[p]).symm.surjective w
  refine ⟨x, -y, nu_injective p A ?_⟩
  rw [← hw, lTensor_gOut_prodRight, map_add, nu_alpha, map_neg, map_neg, nu_beta, sub_eq_add_neg]

end Tensor

end StableAdams.ArithmeticFractureSquare.ArithmeticFracture
