module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.OpenRestriction
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.GroupTheory.GroupAction.Period
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Homotopy.Lifting
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.PuncturedPlane
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite coverings of the punctured unit disc

`Dp = {z : ℂ // 0 < ‖z‖ ∧ ‖z‖ < 1}` (the punctured open unit disc) and the left half-plane
`H = {w : ℂ // w.re < 0}`, with:
* the actual exponential `expD : H → Dp`, a covering map (`isCoveringMap_expD`, restricted from
  Mathlib `Complex.isCoveringMapOn_exp`);
* the actual power maps `powD hm : Dp → Dp`, `z ↦ zᵐ` for `0 < m`, also covering maps
  (`isCoveringMap_powD`, from `isCoveringMapOn_npow`).

No radial identification with `ℂ*` is used: every projection equation is proved for the actual
`exp` and power maps.

**`exists_homeomorph_sigma_powD`**: for every covering `f : E → Dp` with finite fibres there are a
finite `K`, `m : K → ℕ` with `0 < m k`, and `Φ : (Σ k : K, Dp) ≃ₜ E` with
`f (Φ ⟨k, z⟩) = ⟨z ^ m k, _⟩`. Neither surjectivity nor connectedness is assumed; an empty `E`
gives empty `K`.
-/

noncomputable section

open Topology Set

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- The punctured open unit disc. -/
abbrev Dp : Type := {z : ℂ // 0 < ‖z‖ ∧ ‖z‖ < 1}

/-- The left half-plane. -/
abbrev Hl : Type := {w : ℂ // w.re < 0}

/-- The set underlying `Dp`. -/
abbrev dpSet : Set ℂ := {z | 0 < ‖z‖ ∧ ‖z‖ < 1}

lemma norm_exp_lt_one_iff (w : ℂ) : ‖Complex.exp w‖ < 1 ↔ w.re < 0 := by
  rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]

/-- The exponential `H → D*`. -/
def expD (w : Hl) : Dp :=
  ⟨Complex.exp w.1, by rw [Complex.norm_exp]; exact Real.exp_pos _,
    (norm_exp_lt_one_iff w.1).2 w.2⟩

/-- The power maps of `D*`. -/
def powD {m : ℕ} (hm : 0 < m) (z : Dp) : Dp :=
  ⟨z.1 ^ m, by rw [norm_pow]; exact pow_pos z.2.1 m,
    by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) z.2.2 hm.ne'⟩

lemma preimage_exp_dpSet : Complex.exp ⁻¹' dpSet = {w : ℂ | w.re < 0} := by
  ext w
  simp only [mem_preimage, mem_ofPred_eq]
  rw [norm_exp_lt_one_iff]
  exact ⟨fun h => h.2, fun h => ⟨by rw [Complex.norm_exp]; exact Real.exp_pos _, h⟩⟩

lemma isCoveringMap_expD : IsCoveringMap expD := by
  have hon : IsCoveringMapOn Complex.exp dpSet :=
    Complex.isCoveringMapOn_exp.mono fun z hz => by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h0
      have h1 := hz.1
      rw [h0, norm_zero] at h1
      exact lt_irrefl _ h1
  have h := hon.isCoveringMap_restrictPreimage
  have he : (Homeomorph.setCongr preimage_exp_dpSet.symm : Hl ≃ₜ Complex.exp ⁻¹' dpSet) = _ := rfl
  have := h.comp_homeomorph (Homeomorph.setCongr preimage_exp_dpSet.symm)
  exact this

lemma continuous_expD : Continuous expD := isCoveringMap_expD.continuous

lemma preimage_pow_dpSet {m : ℕ} (hm : 0 < m) : (fun z : ℂ => z ^ m) ⁻¹' dpSet = dpSet := by
  ext z
  simp only [mem_preimage, mem_ofPred_eq, norm_pow]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases (norm_nonneg z).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_pow hm.ne'] at h1; exact absurd h1 (lt_irrefl _)
    · by_contra h
      push Not at h
      exact absurd (one_le_pow₀ h : 1 ≤ ‖z‖ ^ m) (not_le.2 h2)
  · rintro ⟨h1, h2⟩
    exact ⟨pow_pos h1 m, pow_lt_one₀ (norm_nonneg _) h2 hm.ne'⟩

lemma isCoveringMap_powD {m : ℕ} (hm : 0 < m) : IsCoveringMap (powD hm) := by
  have hon : IsCoveringMapOn (fun z : ℂ => z ^ m) dpSet :=
    (isCoveringMapOn_npow (𝕜 := ℂ) m (by exact_mod_cast hm.ne')).mono fun z hz => by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h0
      have h1 := hz.1
      rw [h0, norm_zero] at h1
      exact lt_irrefl _ h1
  have h := hon.isCoveringMap_restrictPreimage
  have := h.comp_homeomorph (Homeomorph.setCongr (preimage_pow_dpSet hm).symm)
  exact this

/-! ### Arithmetic in the half-plane -/

lemma re_two_pi_I_int (k : ℤ) : (2 * Real.pi * Complex.I * k).re = 0 := by simp

/-- Translation by `2πik`. -/
def hshift (w : Hl) (k : ℤ) : Hl :=
  ⟨w.1 + 2 * Real.pi * Complex.I * k, by rw [Complex.add_re, re_two_pi_I_int, add_zero]; exact w.2⟩

/-- Multiplication by `m`. -/
def hmul {m : ℕ} (hm : 0 < m) (w : Hl) : Hl :=
  ⟨m * w.1, by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hm) w.2⟩

/-- Division by `m`. -/
def hdiv {m : ℕ} (hm : 0 < m) (w : Hl) : Hl :=
  ⟨w.1 / m, by
    rw [Complex.div_natCast_re]
    exact div_neg_of_neg_of_pos w.2 (by exact_mod_cast hm)⟩

/-- The principal logarithm `D* → H`. -/
def hlog (s : Dp) : Hl :=
  ⟨Complex.log s.1, by rw [Complex.log_re]; exact Real.log_neg s.2.1 s.2.2⟩

lemma expD_hshift (w : Hl) (k : ℤ) : expD (hshift w k) = expD w := by
  apply Subtype.ext
  change Complex.exp (w.1 + _) = Complex.exp w.1
  rw [Complex.exp_add, mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma expD_hmul {m : ℕ} (hm : 0 < m) (w : Hl) : expD (hmul hm w) = powD hm (expD w) := by
  apply Subtype.ext
  change Complex.exp (m * w.1) = Complex.exp w.1 ^ m
  rw [← Complex.exp_nat_mul]

lemma expD_hlog (s : Dp) : expD (hlog s) = s :=
  Subtype.ext (Complex.exp_log fun h => by
    have h1 := s.2.1
    rw [h, norm_zero] at h1
    exact lt_irrefl _ h1)

lemma exists_eq_hshift {a b : Hl} (h : expD a = expD b) : ∃ j : ℤ, a = hshift b j := by
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (congrArg Subtype.val h : Complex.exp a.1 = Complex.exp b.1)
  refine ⟨j, Subtype.ext ?_⟩
  change a.1 = b.1 + _
  rw [hj]
  ring

lemma hshift_hshift (w : Hl) (a b : ℤ) : hshift (hshift w a) b = hshift w (a + b) := by
  apply Subtype.ext
  change w.1 + _ + _ = w.1 + _
  push_cast
  ring

lemma hshift_zero (w : Hl) : hshift w 0 = w := Subtype.ext (by simp [hshift])

lemma hmul_hshift {m : ℕ} (hm : 0 < m) (w : Hl) (j : ℤ) :
    hmul hm (hshift w j) = hshift (hmul hm w) (m * j) := by
  apply Subtype.ext
  change (m : ℂ) * (w.1 + _) = (m : ℂ) * w.1 + _
  push_cast
  ring

lemma hmul_hdiv {m : ℕ} (hm : 0 < m) (w : Hl) : hmul hm (hdiv hm w) = w := by
  apply Subtype.ext
  change (m : ℂ) * (w.1 / m) = w.1
  rw [mul_div_cancel₀ _ (by exact_mod_cast hm.ne')]

lemma hmul_injective {m : ℕ} (hm : 0 < m) : Function.Injective (hmul hm) := fun a b h =>
  Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0) (congrArg Subtype.val h))

lemma continuous_hshift (k : ℤ) : Continuous fun w : Hl => hshift w k :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

lemma continuous_hmul {m : ℕ} (hm : 0 < m) : Continuous (hmul hm) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

instance : SimplyConnectedSpace Hl := by
  have : ContractibleSpace Hl :=
    (convex_halfSpace_re_lt (r := 0)).contractibleSpace ⟨-1, by norm_num⟩
  infer_instance

instance : LocallyPathConnectedSpace Hl :=
  (isOpen_lt Complex.continuous_re continuous_const).locallyPathConnectedSpace

/-! ### Monodromy over `D*` -/

/-- The base point `-1` of the half-plane. -/
def w0 : Hl := ⟨-1, by norm_num⟩

section cover

variable {E : Type} [TopologicalSpace E] {f : E → Dp} (hf : IsCoveringMap f)

/-- The fibre over `exp (-1)`. -/
abbrev FibD (f : E → Dp) : Type := (f ⁻¹' {expD w0} : Set E)

include hf in
lemma existsUnique_liftD (a : Hl) (y : E) (hy : f y = expD a) :
    ∃! L : C(Hl, E), L a = y ∧ f ∘ L = expD :=
  hf.existsUnique_continuousMap_lifts ⟨expD, continuous_expD⟩ a y hy

include hf in
lemma liftD_eq {L L' : C(Hl, E)} (hL : f ∘ L = expD) (hL' : f ∘ L' = expD) {a : Hl}
    (h : L a = L' a) : L = L' :=
  (existsUnique_liftD hf a (L a) (congrFun hL a)).unique ⟨rfl, hL⟩ ⟨h.symm, hL'⟩

/-- **The lift of `exp` through `x`.** -/
def liftD (x : FibD f) : C(Hl, E) := (existsUnique_liftD hf w0 x.1 x.2).exists.choose

lemma liftD_w0 (x : FibD f) : liftD hf x w0 = x.1 :=
  (existsUnique_liftD hf w0 x.1 x.2).exists.choose_spec.1

lemma f_liftD (x : FibD f) : f ∘ liftD hf x = expD :=
  (existsUnique_liftD hf w0 x.1 x.2).exists.choose_spec.2

lemma f_liftD_apply (x : FibD f) (w : Hl) : f (liftD hf x w) = expD w := congrFun (f_liftD hf x) w

/-- The shifted lift. -/
def shiftD (L : C(Hl, E)) (k : ℤ) : C(Hl, E) := L.comp ⟨fun w => hshift w k, continuous_hshift k⟩

lemma f_shiftD (x : FibD f) (k : ℤ) : f ∘ shiftD (liftD hf x) k = expD := by
  funext w
  change f (liftD hf x (hshift w k)) = expD w
  rw [f_liftD_apply hf, expD_hshift]

/-- The monodromy map. -/
def monoMapD (x : FibD f) : FibD f :=
  ⟨liftD hf x (hshift w0 1), by
    change f _ = _
    rw [f_liftD_apply hf, expD_hshift]⟩

lemma liftD_shift_one (x : FibD f) (w : Hl) :
    liftD hf x (hshift w 1) = liftD hf (monoMapD hf x) w := by
  have := liftD_eq hf (f_shiftD hf x 1) (f_liftD hf (monoMapD hf x)) (a := w0)
    (by change liftD hf x (hshift w0 1) = _; rw [liftD_w0]; rfl)
  exact congrArg (fun L : C(Hl, E) => L w) this

lemma monoMapD_injective : Function.Injective (monoMapD hf) := by
  intro x y h
  have h1 : ∀ w, liftD hf x (hshift w 1) = liftD hf y (hshift w 1) := fun w => by
    rw [liftD_shift_one, liftD_shift_one, h]
  have := h1 (hshift w0 (-1))
  rw [hshift_hshift, neg_add_cancel, hshift_zero, liftD_w0, liftD_w0] at this
  exact Subtype.ext this

variable (hfin : (f ⁻¹' {expD w0}).Finite)

omit [TopologicalSpace E] in
include hfin in
lemma finite_fibD : Finite (FibD f) := hfin.to_subtype

/-- **The monodromy permutation.** -/
def monoD : Equiv.Perm (FibD f) :=
  have := finite_fibD hfin
  Equiv.ofBijective (monoMapD hf) (Finite.injective_iff_bijective.mp (monoMapD_injective hf))

lemma liftD_add_nat (x : FibD f) (w : Hl) (n : ℕ) :
    liftD hf x (hshift w n) = liftD hf ((monoD hf hfin ^ n) x) w := by
  induction n generalizing w with
  | zero => rw [Nat.cast_zero, hshift_zero, pow_zero]; rfl
  | succ n ih =>
    have : hshift w ((n + 1 : ℕ) : ℤ) = hshift (hshift w 1) n := by
      rw [hshift_hshift]; congr 1; push_cast; ring
    rw [this, ih, liftD_shift_one, pow_succ', Equiv.Perm.mul_apply]
    rfl

lemma liftD_add_int (x : FibD f) (w : Hl) (k : ℤ) :
    liftD hf x (hshift w k) = liftD hf ((monoD hf hfin ^ k) x) w := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast]
    exact liftD_add_nat hf hfin x w n
  · let y := (monoD hf hfin ^ (-(n : ℤ))) x
    have h := liftD_add_nat hf hfin y (hshift w (-(n : ℤ))) n
    have hy : (monoD hf hfin ^ n) y = x := by
      change (monoD hf hfin ^ (n : ℤ) * monoD hf hfin ^ (-(n : ℤ))) x = x
      rw [← zpow_add, add_neg_cancel, zpow_zero]
      rfl
    rw [hy, hshift_hshift, neg_add_cancel, hshift_zero] at h
    exact h.symm

include hf in
lemma eq_of_liftD_eq {x y : FibD f} {w : Hl} (h : liftD hf x w = liftD hf y w) : x = y := by
  have := liftD_eq hf (f_liftD hf x) (f_liftD hf y) h
  apply Subtype.ext
  rw [← liftD_w0 hf x, ← liftD_w0 hf y, this]

lemma exists_liftD (e : E) : ∃ (x : FibD f) (w : Hl), liftD hf x w = e := by
  obtain ⟨L, ⟨hLw, hLf⟩, -⟩ := existsUnique_liftD hf (hlog (f e)) e (expD_hlog (f e)).symm
  have hx : L w0 ∈ f ⁻¹' {expD w0} := congrFun hLf w0
  refine ⟨⟨L w0, hx⟩, hlog (f e), ?_⟩
  have : liftD hf ⟨L w0, hx⟩ = L := liftD_eq hf (f_liftD hf _) hLf (a := w0) (liftD_w0 hf _)
  rw [this, hLw]

/-- The monodromy orbit relation. -/
def orbSetoidD : Setoid (FibD f) where
  r x y := ∃ j : ℤ, (monoD hf hfin ^ j) x = y
  iseqv := ⟨fun _ => ⟨0, rfl⟩, fun ⟨j, hj⟩ => ⟨-j, by
      rw [← hj]
      change (monoD hf hfin ^ (-j) * monoD hf hfin ^ j) _ = _
      rw [← zpow_add, neg_add_cancel, zpow_zero]
      rfl⟩, fun ⟨j, hj⟩ ⟨j', hj'⟩ => ⟨j' + j, by
      rw [← hj', ← hj, zpow_add]
      rfl⟩⟩

/-- **The monodromy orbits.** -/
abbrev OrbD : Type := Quotient (orbSetoidD hf hfin)

instance : Finite (OrbD hf hfin) := by
  have := finite_fibD hfin
  infer_instance

/-- The chosen point of an orbit. -/
def repD (k : OrbD hf hfin) : FibD f := Quotient.out k

/-- **The length of an orbit.** -/
def perD (k : OrbD hf hfin) : ℕ := MulAction.period (monoD hf hfin) (repD hf hfin k)

lemma perD_pos (k : OrbD hf hfin) : 0 < perD hf hfin k := by
  have := finite_fibD hfin
  exact MulAction.period_pos_of_orderOf_pos (isOfFinOrder_of_finite _).orderOf_pos _

lemma monoD_zpow_per (k : OrbD hf hfin) (j : ℤ) :
    (monoD hf hfin ^ ((perD hf hfin k : ℤ) * j)) (repD hf hfin k) = repD hf hfin k :=
  (MulAction.zpow_smul_eq_iff_period_dvd (g := monoD hf hfin) (a := repD hf hfin k)).2 (Dvd.intro j rfl)

/-- **The sheet over an orbit**: `s ↦ liftD x_k (m_k · log s)`. -/
def sheetD (k : OrbD hf hfin) (s : Dp) : E :=
  liftD hf (repD hf hfin k) (hmul (perD_pos hf hfin k) (hlog s))

lemma sheetD_eq (k : OrbD hf hfin) {s : Dp} {u : Hl} (hu : expD u = s) :
    sheetD hf hfin k s = liftD hf (repD hf hfin k) (hmul (perD_pos hf hfin k) u) := by
  obtain ⟨j, hj⟩ := exists_eq_hshift (show expD (hlog s) = expD u by rw [expD_hlog, hu])
  unfold sheetD
  rw [hj, hmul_hshift, liftD_add_int, monoD_zpow_per]

lemma f_sheetD (k : OrbD hf hfin) (s : Dp) :
    f (sheetD hf hfin k s) = powD (perD_pos hf hfin k) s := by
  unfold sheetD
  rw [f_liftD_apply hf, expD_hmul, expD_hlog]

lemma continuous_sheetD (k : OrbD hf hfin) : Continuous (sheetD hf hfin k) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨φ, hu₀, hφ⟩ := isCoveringMap_expD.isLocalHomeomorph (hlog s₀)
  have hs₀ : s₀ ∈ φ.target := by
    have := φ.map_source hu₀
    rw [← hφ, expD_hlog] at this
    exact this
  have heq : (fun s => liftD hf (repD hf hfin k) (hmul (perD_pos hf hfin k) (φ.symm s))) =ᶠ[𝓝 s₀]
      sheetD hf hfin k := by
    filter_upwards [φ.open_target.mem_nhds hs₀] with s hs
    refine (sheetD_eq hf hfin k ?_).symm
    rw [hφ]
    exact φ.right_inv hs
  refine ContinuousAt.congr ?_ heq
  exact (liftD hf (repD hf hfin k)).continuous.continuousAt.comp
    ((continuous_hmul _).continuousAt.comp (φ.continuousAt_symm hs₀))

lemma repD_rel (x : FibD f) : ∃ j : ℤ, (monoD hf hfin ^ j) (repD hf hfin ⟦x⟧) = x :=
  Quotient.exact (Quotient.out_eq (s := orbSetoidD hf hfin) ⟦x⟧)

/-- The map from the sheets. -/
def sheetMapD (p : Σ _ : OrbD hf hfin, Dp) : E := sheetD hf hfin p.1 p.2

lemma bijective_sheetMapD : Function.Bijective (sheetMapD hf hfin) := by
  constructor
  · rintro ⟨k, s⟩ ⟨k', s'⟩ h
    change sheetD hf hfin k s = sheetD hf hfin k' s' at h
    unfold sheetD at h
    have he : expD (hmul (perD_pos hf hfin k') (hlog s')) =
        expD (hmul (perD_pos hf hfin k) (hlog s)) := by
      rw [← f_liftD_apply hf (repD hf hfin k'), ← h, f_liftD_apply hf]
    obtain ⟨j, hj⟩ := exists_eq_hshift he
    rw [hj, liftD_add_int hf hfin] at h
    have hx := eq_of_liftD_eq hf h
    have hkk : k' = k := by
      rw [← Quotient.out_eq k, ← Quotient.out_eq k']
      exact Quotient.sound ⟨j, hx.symm⟩
    subst hkk
    obtain ⟨t, ht⟩ :=
      (MulAction.zpow_smul_eq_iff_period_dvd (g := monoD hf hfin) (a := repD hf hfin k')).1 hx.symm
    have hj' : j = (perD hf hfin k' : ℤ) * t := ht
    rw [hj', ← hmul_hshift] at hj
    have hlog' := hmul_injective _ hj
    have hss : s' = s := by
      rw [← expD_hlog s', ← expD_hlog s, hlog', expD_hshift]
    rw [hss]
  · intro e
    obtain ⟨x, w, rfl⟩ := exists_liftD hf e
    obtain ⟨j, hj⟩ := repD_rel hf hfin x
    let k : OrbD hf hfin := ⟦x⟧
    refine ⟨⟨k, expD (hdiv (perD_pos hf hfin k) (hshift w j))⟩, ?_⟩
    change sheetD hf hfin k _ = _
    rw [sheetD_eq hf hfin k rfl, hmul_hdiv, liftD_add_int hf hfin, hj]

/-- **The homeomorphism from the power sheets.** -/
def sheetHomeoD : (Σ _ : OrbD hf hfin, Dp) ≃ₜ E :=
  homeoOfOver (p := fun x => powD (perD_pos hf hfin x.1) x.2)
    (isLocalHomeomorph_sigma (fun k => powD (perD_pos hf hfin k))
      fun k => (isCoveringMap_powD (perD_pos hf hfin k)).isLocalHomeomorph)
    hf.isLocalHomeomorph (sheetMapD hf hfin)
    (continuous_sigma fun k => continuous_sheetD hf hfin k) (bijective_sheetMapD hf hfin)
    fun x => f_sheetD hf hfin x.1 x.2

end cover

/-- **Every finite covering of the punctured unit disc is a finite disjoint union of actual power
coverings `z ↦ zᵐ`.** -/
theorem exists_homeomorph_sigma_powD {E : Type} [TopologicalSpace E] {f : E → Dp}
    (hf : IsCoveringMap f) (hfin : ∀ z, (f ⁻¹' {z}).Finite) :
    ∃ (K : Type) (_ : Finite K) (m : K → ℕ) (hm : ∀ k, 0 < m k),
      ∃ Φ : (Σ _ : K, Dp) ≃ₜ E, ∀ k z, f (Φ ⟨k, z⟩) = powD (hm k) z :=
  ⟨OrbD hf (hfin _), inferInstance, perD hf (hfin _), perD_pos hf (hfin _), sheetHomeoD hf (hfin _),
    fun k z => f_sheetD hf (hfin _) k z⟩

end Artin

end StableAdams.EtaleHomotopyType
