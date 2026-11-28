module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.IntervalCone
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

/-!
# The realized disk cone and the compactified sphere

For `n : ℕ` let `V = ℂⁿ`, `V° = ℂⁿ ∖ 0` and `ι : V° ↪ V`. The realized disk model `|Dⁿ|` is the realization of
the split simplicial cone of `ι`, homeomorphic (`StableAdams.SimplicialSpaceRealization.coneHomeo`) to the ordinary based mapping cone
`M(ι) = (∗ ⊔ V ⊔ V° × I) / ((u, 0) ∼ ∗, (u, 1) ∼ u)`.

* `hGen`, **`coneSph`**: the map `M(ι) → V⁺ = OnePoint V`, `∗ ↦ ∞`, `a ↦ a`, `(u, τ) ↦ τ⁻¹ u` (`∞` at `τ = 0`). It is
  continuous for the actual quotient topology on all of `V° × I` (`continuous_hGen`): near `(u₀, 0)` one has
  `‖τ⁻¹ u‖ ≥ ‖u‖ / τ → ∞` because `u₀ ≠ 0`.

**The exterior defect.** The paper's formula `h(r, w) = w / r` was stated on the subspace with
`|w| ≥ 0`, i.e. all of `V°`, together with an implicit metric cone topology. In that topology the sequence
`(r v, r)`, `r → 0`, would converge to the basepoint while `h` stays at `v`, so the formula is not continuous there.
In the realization actually used here (the quotient `M(ι)`, `coneHomeo`) that sequence does not converge to the
basepoint: it is closed and discrete in `V° × I` (its only accumulation point `(0, 0)` lies outside `V° × I`). On this
model `h` is continuous on the whole cone and equivariant for the full linear `GL_n(ℂ)` (`coneSph_lin`). No exterior
restriction and no compact form are needed for the map itself.
-/

open Topology Filter unitInterval StableAdams.SimplicialSpaceRealization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable (n : ℕ)

/-- `ℂⁿ`. -/
abbrev V : Type := Fin n → ℂ

/-- `ℂⁿ ∖ 0`. -/
abbrev Vo : Type := ({0}ᶜ : Set (V n))

/-- The inclusion `ℂⁿ ∖ 0 ↪ ℂⁿ`. -/
def iota : C(Vo n, V n) := ⟨Subtype.val, continuous_subtype_val⟩

variable {n}

/-- **Convergence to `∞`** in `V⁺` from norms tending to infinity (generic). -/
theorem tendsto_infty_of_norm {α : Type*} {l : Filter α} (g : α → OnePoint (V n))
    (h : ∀ R : ℝ, ∀ᶠ x in l, g x = OnePoint.infty ∨ ∃ v : V n, g x = ↑v ∧ R < ‖v‖) :
    Tendsto g l (𝓝 OnePoint.infty) := by
  rw [tendsto_nhds]
  intro s hs hinf
  obtain ⟨-, hK⟩ := (OnePoint.isOpen_iff_of_mem hinf).1 hs
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  filter_upwards [h R] with x hx
  rcases hx with hx | ⟨v, hv, hvR⟩
  · rw [Set.mem_preimage, hx]; exact hinf
  · rw [Set.mem_preimage, hv]
    by_contra hns
    exact absurd (hR v hns) (not_le.2 hvR)

/-- The generator map `∗ ↦ ∞`, `a ↦ a`, `(u, τ) ↦ τ⁻¹ u`. -/
def hU (p : Vo n × I) : OnePoint (V n) :=
  if (p.2 : ℝ) = 0 then OnePoint.infty else ↑(((p.2 : ℝ)⁻¹ : ℂ) • (p.1 : V n))

theorem continuous_hU : Continuous (hU (n := n)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u, τ⟩
  by_cases hτ : (τ : ℝ) = 0
  · have hu : 0 < ‖(u : V n)‖ := norm_pos_iff.2 u.2
    have hval : hU (u, τ) = OnePoint.infty := ite_eq_left_iff.2 (fun h => absurd hτ h)
    rw [ContinuousAt, hval]
    refine tendsto_infty_of_norm _ fun R => ?_
    have h1 : ∀ᶠ q in 𝓝 (u, τ), ‖(u : V n)‖ / 2 < ‖(q.1 : V n)‖ :=
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.eventually
        (lt_mem_nhds (half_lt_self hu))
    have hε : 0 < ‖(u : V n)‖ / 2 / (|R| + 1) := div_pos (half_pos hu) (by positivity)
    have h2 : ∀ᶠ q in 𝓝 (u, τ), ((q.2 : I) : ℝ) < ‖(u : V n)‖ / 2 / (|R| + 1) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
        (gt_mem_nhds (by show ((τ : I) : ℝ) < _; rw [hτ]; exact hε))
    filter_upwards [h1, h2] with q hq1 hq2
    by_cases hq : ((q.2 : I) : ℝ) = 0
    · left; exact ite_eq_left_iff.2 (fun h => absurd hq h)
    · right
      refine ⟨((q.2 : ℝ)⁻¹ : ℂ) • (q.1 : V n), ite_eq_right_iff.2 (fun h => absurd h hq), ?_⟩
      have hpos : 0 < ((q.2 : I) : ℝ) := lt_of_le_of_ne (q.2.2.1) (Ne.symm hq)
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < |R| + 1)] at hq2
      have : R < (|R| + 1) := by linarith [le_abs_self R]
      calc R < (|R| + 1) := this
        _ ≤ ‖(u : V n)‖ / 2 / ((q.2 : I) : ℝ) := by
          rw [le_div_iff₀ hpos]; linarith
        _ ≤ ((q.2 : I) : ℝ)⁻¹ * ‖(q.1 : V n)‖ := by
          rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hq1.le (inv_nonneg.2 hpos.le)
  · have hev : hU (n := n) =ᶠ[𝓝 (u, τ)] fun q => ↑(((q.2 : ℝ)⁻¹ : ℂ) • (q.1 : V n)) := by
      have : ∀ᶠ q in 𝓝 (u, τ), ((q.2 : I) : ℝ) ≠ 0 :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.eventually_ne hτ
      filter_upwards [this] with q hq
      exact ite_eq_right_iff.2 (fun h => absurd h hq)
    refine ContinuousAt.congr ?_ hev.symm
    have hc : Continuous fun q : Vo n × I => ((((q.2 : I) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
    have hne : (((τ : I) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hτ
    exact OnePoint.continuous_coe.continuousAt.comp
      ((hc.continuousAt.inv₀ hne).smul (continuous_subtype_val.comp continuous_fst).continuousAt)

/-- The generator map on `∗ ⊔ V ⊔ V° × I`. -/
def hGen : Unit ⊕ V n ⊕ (Vo n × I) → OnePoint (V n)
  | .inl _ => OnePoint.infty
  | .inr (.inl a) => (a : OnePoint (V n))
  | .inr (.inr p) => hU p

theorem continuous_hGen : Continuous (hGen (n := n)) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨OnePoint.continuous_coe, continuous_hU⟩⟩

theorem hU_zero (u : Vo n) : hU (u, 0) = OnePoint.infty := ite_eq_left_iff.2 fun h => absurd rfl h

theorem hU_one (u : Vo n) : hU (u, 1) = ((u : V n) : OnePoint (V n)) := by
  have h1 : ((1 : I) : ℝ) ≠ 0 := one_ne_zero
  show (if ((1 : I) : ℝ) = 0 then _ else _) = _
  rw [ite_eq_right_iff.2 fun h => absurd h h1]
  simp

/-- **The cone-to-sphere map** `M(ι) → V⁺`. -/
def coneSph : C(MCone (iota n), OnePoint (V n)) where
  toFun := Quot.lift hGen fun a b h => by
    cases h with
    | zero x => exact hU_zero x
    | one x => exact hU_one x
  continuous_toFun := continuous_quot_lift _ continuous_hGen

@[simp] theorem coneSph_base : coneSph (mcBase (f := iota n)) = OnePoint.infty := rfl

@[simp] theorem coneSph_A (a : V n) : coneSph (mcA (f := iota n) a) = (a : OnePoint (V n)) := rfl

@[simp] theorem coneSph_U (u : Vo n) (τ : I) : coneSph (mcU (f := iota n) u τ) = hU (u, τ) := rfl

/-! ### Linear equivariance -/

/-- A linear automorphism of `V` acting on `V°`. -/
def linVo (g : (V n) ≃L[ℂ] (V n)) (u : Vo n) : Vo n :=
  ⟨g u, fun h => u.2 (g.injective (h.trans g.map_zero.symm))⟩

/-- The induced self-map of `M(ι)`. -/
def coneLin (g : (V n) ≃L[ℂ] (V n)) : C(MCone (iota n), MCone (iota n)) where
  toFun := Quot.lift (fun x => mcMk (f := iota n) (match x with
      | .inl _ => .inl ()
      | .inr (.inl a) => .inr (.inl (g a))
      | .inr (.inr (u, τ)) => .inr (.inr (linVo g u, τ)))) fun a b h => by
    cases h with
    | zero x => exact Quot.sound (MRel.zero _)
    | one x => exact Quot.sound (MRel.one _)
  continuous_toFun := by
    refine continuous_quot_lift _ ((mcMk (f := iota n)).continuous.comp ?_)
    refine continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨?_, ?_⟩⟩
    · exact continuous_inr.comp (continuous_inl.comp g.continuous)
    · refine continuous_inr.comp (continuous_inr.comp ?_)
      exact (Continuous.subtype_mk (g.continuous.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
        continuous_snd

/-- The induced self-map of `V⁺`. -/
def sphLin (g : (V n) ≃L[ℂ] (V n)) : OnePoint (V n) → OnePoint (V n) := OnePoint.map g

/-- **`coneSph` is equivariant for every linear automorphism.** -/
theorem coneSph_lin (g : (V n) ≃L[ℂ] (V n)) (x : MCone (iota n)) :
    coneSph (coneLin g x) = sphLin g (coneSph x) := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | a | ⟨u, τ⟩
  · rfl
  · rfl
  · show hU (linVo g u, τ) = OnePoint.map g (hU (u, τ))
    by_cases hτ : (τ : ℝ) = 0
    · rw [show hU (linVo g u, τ) = OnePoint.infty from ite_eq_left_iff.2 fun h => absurd hτ h,
        show hU (u, τ) = OnePoint.infty from ite_eq_left_iff.2 fun h => absurd hτ h]
      rfl
    · rw [show hU (linVo g u, τ) = ↑((((τ : ℝ))⁻¹ : ℂ) • (g u)) from ite_eq_right_iff.2 fun h => absurd h hτ,
        show hU (u, τ) = ↑((((τ : ℝ))⁻¹ : ℂ) • (u : V n)) from ite_eq_right_iff.2 fun h => absurd h hτ]
      show _ = ((g (((((τ : ℝ))⁻¹ : ℂ) • (u : V n)) : V n) : OnePoint (V n)))
      rw [g.map_smul]

/-! ### The section `V⁺ → M(ι)` -/

lemma ne_zero_of_one_le {v : V n} (h : 1 ≤ ‖v‖) : v ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h; exact absurd h (by norm_num)

/-- The normalized point `‖v‖⁻¹ v` of `V°`. -/
def unitVo (v : V n) (hv : v ≠ 0) : Vo n :=
  ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, smul_ne_zero (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.2 hv)) hv⟩

/-- `min 1 ‖v‖⁻¹ ∈ I`. -/
def invI (v : V n) : I := ⟨min 1 ‖v‖⁻¹, le_min zero_le_one (inv_nonneg.2 (norm_nonneg v)), min_le_left _ _⟩

/-- The outer branch of the section. -/
def secOut (v : V n) : MCone (iota n) :=
  if hv : v = 0 then mcBase (f := iota n) else mcU (f := iota n) (unitVo v hv) (invI v)

/-- The section on `V`: `v ↦ v` for `‖v‖ ≤ 1`, `v ↦ (‖v‖⁻¹ v, ‖v‖⁻¹)` for `‖v‖ ≥ 1`. -/
def sec0 (v : V n) : MCone (iota n) := if ‖v‖ ≤ 1 then mcA (f := iota n) v else secOut v

theorem continuousOn_secOut : ContinuousOn (secOut (n := n)) {v | v ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : ({v | v ≠ 0} : Set (V n)).domRestrict (secOut (n := n)) =
      fun x => mcU (f := iota n) (unitVo x.1 x.2) (invI x.1) := by
    funext x
    have hx : (x : V n) ≠ 0 := x.2
    simp only [Set.domRestrict_apply, secOut, hx, ↓reduceDIte]
  rw [e]
  refine (mcMk (f := iota n)).continuous.comp (continuous_inr.comp (continuous_inr.comp ?_))
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_subtype_val).inv₀
      fun x : {v : V n | v ≠ 0} => norm_ne_zero_iff.2 x.2)).smul continuous_subtype_val
  · refine Continuous.subtype_mk ?_ _
    exact continuous_const.min ((continuous_norm.comp continuous_subtype_val).inv₀ fun x => norm_ne_zero_iff.2 x.2)

theorem continuous_sec0 : Continuous (sec0 (n := n)) := by
  refine continuous_if_le continuous_norm continuous_const
    ((mcMk (f := iota n)).continuous.comp (continuous_inr.comp continuous_inl)).continuousOn ?_ ?_
  · exact continuousOn_secOut.mono fun v hv => ne_zero_of_one_le hv
  · intro v hv
    have hv0 : v ≠ 0 := ne_zero_of_one_le hv.ge
    simp only [secOut, hv0, ↓reduceDIte]
    have hu : unitVo v hv0 = ⟨v, hv0⟩ := Subtype.ext (by simp [unitVo, hv])
    have ht : invI v = 1 := Subtype.ext (by simp [invI, hv])
    rw [hu, ht, mcU_one]
    rfl

/-- The unit sphere of `V`, as a compact subset of `V°`. -/
def sphVo : Set (Vo n) := Subtype.val ⁻¹' Metric.sphere (0 : V n) 1

theorem isCompact_sphVo : IsCompact (sphVo (n := n)) := by
  have hc : IsCompact (Metric.sphere (0 : V n) 1) := isCompact_sphere 0 1
  have hsub : Metric.sphere (0 : V n) 1 ⊆ Set.range (Subtype.val : Vo n → V n) := fun v hv =>
    ⟨⟨v, fun h => by rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv; exact zero_ne_one hv⟩, rfl⟩
  exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hsub).2 hc

/-- **The section** `V⁺ → M(ι)`. -/
def sphSecFun (x : OnePoint (V n)) : MCone (iota n) := OnePoint.elim x (mcBase (f := iota n)) sec0

theorem continuousAt_sphSec_infty : ContinuousAt (sphSecFun (n := n)) OnePoint.infty := by
  rw [OnePoint.continuousAt_infty]
  intro W hW
  obtain ⟨W', hW'W, hW'o, hbW'⟩ := mem_nhds_iff.1 hW
  let P : Set (Vo n × I) := (fun p => mcU (f := iota n) p.1 p.2) ⁻¹' W'
  have hPo : IsOpen P := hW'o.preimage ((mcMk (f := iota n)).continuous.comp
    (continuous_inr.comp (continuous_inr.comp continuous_id)))
  have hsub : sphVo ×ˢ ({0} : Set I) ⊆ P := by
    rintro ⟨u, τ⟩ ⟨-, hτ⟩
    have hτ0 : τ = 0 := Set.mem_singleton_iff.1 hτ
    subst hτ0
    show mcU (f := iota n) u 0 ∈ W'
    rw [mcU_zero]; exact hbW'
  obtain ⟨Uu, Vv, -, hVo, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_sphVo isCompact_singleton hPo hsub
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVo 0 (h0V rfl)
  refine ⟨Metric.closedBall 0 (max 1 (2 / ε)), Metric.isClosed_closedBall, isCompact_closedBall 0 _, ?_⟩
  intro v hv
  have hv' : max 1 (2 / ε) < ‖v‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hv
  have h1 : 1 < ‖v‖ := lt_of_le_of_lt (le_max_left _ _) hv'
  have hv0 : v ≠ 0 := ne_zero_of_one_le h1.le
  apply hW'W
  show sec0 v ∈ W'
  have hs : sec0 v = mcU (f := iota n) (unitVo v hv0) (invI v) := by
    simp only [sec0, not_le.2 h1, ↓reduceIte, secOut, hv0, ↓reduceDIte]
  rw [hs]
  refine hUV (show (unitVo v hv0, invI v) ∈ Uu ×ˢ Vv from ⟨hKU ?_, hεV ?_⟩)
  · show ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : V n) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  · have hpos : 0 < ‖v‖ := lt_trans zero_lt_one h1
    have hinv : (invI v : ℝ) = ‖v‖⁻¹ := min_eq_right (inv_le_one_of_one_le₀ h1.le)
    rw [Metric.mem_ball, Subtype.dist_eq, hinv, show ((0 : I) : ℝ) = 0 from rfl, Real.dist_eq, sub_zero,
      abs_of_pos (inv_pos.2 hpos)]
    have h2 : 2 / ε < ‖v‖ := lt_of_le_of_lt (le_max_right _ _) hv'
    rw [inv_lt_comm₀ hpos hε]
    calc ε⁻¹ < 2 / ε := by rw [div_eq_mul_inv]; linarith [inv_pos.2 hε]
      _ < ‖v‖ := h2

theorem continuous_sphSecFun : Continuous (sphSecFun (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty => exact continuousAt_sphSec_infty
  | coe v => exact OnePoint.continuousAt_coe.2 continuous_sec0.continuousAt

/-- The section as a continuous map. -/
def sphSec : C(OnePoint (V n), MCone (iota n)) := ⟨sphSecFun, continuous_sphSecFun⟩

/-- **`h ∘ s = id`.** -/
theorem coneSph_sphSec (x : OnePoint (V n)) : coneSph (sphSec x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v =>
    show coneSph (sec0 v) = (v : OnePoint (V n))
    by_cases hv : ‖v‖ ≤ 1
    · simp only [sec0, hv, ↓reduceIte, coneSph_A]
    · have h1 : 1 < ‖v‖ := not_le.1 hv
      have hv0 : v ≠ 0 := ne_zero_of_one_le h1.le
      simp only [sec0, hv, ↓reduceIte, secOut, hv0, ↓reduceDIte, coneSph_U]
      have hinv : (invI v : ℝ) = ‖v‖⁻¹ := min_eq_right (inv_le_one_of_one_le₀ h1.le)
      have hne : (invI v : ℝ) ≠ 0 := by rw [hinv]; exact inv_ne_zero (norm_ne_zero_iff.2 hv0)
      show (if ((invI v : I) : ℝ) = 0 then _ else _) = _
      rw [ite_eq_right_iff.2 fun h => absurd h hne, hinv]
      congr 1
      show (((‖v‖⁻¹ : ℝ) : ℂ))⁻¹ • (((‖v‖⁻¹ : ℝ) : ℂ) • v) = v
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.2 hv0)), one_smul]

/-! ### The deformation `s ∘ h ≃ id` -/

/-- The scaling on the `V` piece. -/
def muA (a : V n) (t : I) : ℝ := (1 - t) + t * min 1 ‖a‖⁻¹

/-- The scaling on the `V° × I` piece. -/
def muU (u : Vo n) (τ : I) (t : I) : ℝ := (1 - t) + t / max ‖(u : V n)‖ τ

lemma min_pos_of_ne {a : V n} (ha : a ≠ 0) : 0 < min 1 ‖a‖⁻¹ :=
  lt_min one_pos (inv_pos.2 (norm_pos_iff.2 ha))

lemma muA_pos {a : V n} (ha : a ≠ 0) (t : I) : 0 < muA a t := by
  have hm := min_pos_of_ne ha
  have hm1 : min 1 ‖a‖⁻¹ ≤ 1 := min_le_left _ _
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  unfold muA; nlinarith

lemma muA_le_one (a : V n) (t : I) : muA a t ≤ 1 := by
  have hm1 : min 1 ‖a‖⁻¹ ≤ 1 := min_le_left _ _
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  unfold muA; nlinarith

lemma max_pos_U (u : Vo n) (τ : I) : 0 < max ‖(u : V n)‖ τ :=
  lt_of_lt_of_le (norm_pos_iff.2 u.2) (le_max_left _ _)

lemma muU_pos (u : Vo n) (τ t : I) : 0 < muU u τ t := by
  have hm := max_pos_U u τ
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h1 : 0 ≤ (t : ℝ) / max ‖(u : V n)‖ τ := div_nonneg ht0 hm.le
  unfold muU
  by_cases h : (t : ℝ) = 1
  · rw [h]; simp [hm]
  · have : 0 < 1 - (t : ℝ) := by
      rcases lt_or_eq_of_le ht1 with hlt | heq
      · linarith
      · exact absurd heq h
    linarith

lemma muU_mul_le_one (u : Vo n) (τ t : I) : muU u τ t * τ ≤ 1 := by
  have hm := max_pos_U u τ
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hτ0 : (0 : ℝ) ≤ τ := τ.2.1
  have hτ1 : (τ : ℝ) ≤ 1 := τ.2.2
  have hq : (τ : ℝ) / max ‖(u : V n)‖ τ ≤ 1 := (div_le_one hm).2 (le_max_right _ _)
  unfold muU
  have e : ((1 - (t : ℝ)) + t / max ‖(u : V n)‖ τ) * τ = (1 - t) * τ + t * (τ / max ‖(u : V n)‖ τ) := by ring
  rw [e]
  nlinarith

/-- `muA ∈ I`. -/
def muAI (a : V n) (t : I) : I :=
  ⟨muA a t, by
    have hm : 0 ≤ min 1 ‖a‖⁻¹ := le_min zero_le_one (inv_nonneg.2 (norm_nonneg a))
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    unfold muA; nlinarith, muA_le_one a t⟩

/-- `muU · τ ∈ I`. -/
def muUτ (u : Vo n) (τ t : I) : I :=
  ⟨muU u τ t * τ, mul_nonneg (muU_pos u τ t).le τ.2.1, muU_mul_le_one u τ t⟩

/-- The scaled point of `V°`. -/
def scaleVo (r : ℝ) (hr : 0 < r) (u : Vo n) : Vo n :=
  ⟨((r : ℝ) : ℂ) • (u : V n), smul_ne_zero (by exact_mod_cast hr.ne') u.2⟩

/-- The outer branch on `V`. -/
def outA (t : I) (a : V n) : MCone (iota n) :=
  if ha : a = 0 then mcBase (f := iota n) else mcU (f := iota n) (scaleVo (muA a t) (muA_pos ha t) ⟨a, ha⟩) (muAI a t)

/-- **The deformation on generators.** -/
def Hgen (t : I) : Unit ⊕ V n ⊕ (Vo n × I) → MCone (iota n)
  | .inl _ => mcBase (f := iota n)
  | .inr (.inl a) => if ‖a‖ ≤ 1 then mcA (f := iota n) a else outA t a
  | .inr (.inr (u, τ)) => mcU (f := iota n) (scaleVo (muU u τ t) (muU_pos u τ t) u) (muUτ u τ t)

lemma muA_of_norm_one {a : V n} (ha : ‖a‖ = 1) (t : I) : muA a t = 1 := by
  simp [muA, ha]

lemma muU_one_of_le {u : Vo n} (hu : ‖(u : V n)‖ ≤ 1) (t : I) : muU u 1 t = 1 := by
  simp [muU, max_eq_right hu]

lemma muU_one_of_gt {u : Vo n} (hu : 1 < ‖(u : V n)‖) (t : I) : muU u 1 t = muA (u : V n) t := by
  have hpos : 0 < ‖(u : V n)‖ := lt_trans one_pos hu
  simp only [muU, muA, Set.Icc.coe_one, max_eq_left hu.le, min_eq_right (inv_le_one_of_one_le₀ hu.le),
    div_eq_mul_inv]

lemma Hgen_zero_rel (t : I) (u : Vo n) : Hgen t (.inr (.inr (u, 0))) = mcBase (f := iota n) := by
  have h0 : muUτ u 0 t = 0 := Subtype.ext (by simp [muUτ])
  show mcU (f := iota n) _ (muUτ u 0 t) = _
  rw [h0, mcU_zero]

lemma Hgen_one_rel (t : I) (u : Vo n) : Hgen t (.inr (.inr (u, 1))) = Hgen t (.inr (.inl (u : V n))) := by
  show mcU (f := iota n) (scaleVo (muU u 1 t) (muU_pos u 1 t) u) (muUτ u 1 t) =
    if ‖(u : V n)‖ ≤ 1 then mcA (f := iota n) (u : V n) else outA t (u : V n)
  by_cases hu : ‖(u : V n)‖ ≤ 1
  · simp only [hu, ↓reduceIte]
    have e1 : scaleVo (muU u 1 t) (muU_pos u 1 t) u = u := Subtype.ext (by simp [scaleVo, muU_one_of_le hu t])
    have e2 : muUτ u 1 t = 1 := Subtype.ext (by simp [muUτ, muU_one_of_le hu t])
    rw [e1, e2, mcU_one]; rfl
  · simp only [hu, ↓reduceIte]
    have hgt : 1 < ‖(u : V n)‖ := not_le.1 hu
    have hu0 : (u : V n) ≠ 0 := u.2
    simp only [outA, hu0, ↓reduceDIte]
    have e1 : scaleVo (muU u 1 t) (muU_pos u 1 t) u = scaleVo (muA (u : V n) t) (muA_pos hu0 t) ⟨(u : V n), hu0⟩ :=
      Subtype.ext (by simp [scaleVo, muU_one_of_gt hgt t])
    have e2 : muUτ u 1 t = muAI (u : V n) t := Subtype.ext (by simp [muUτ, muAI, muU_one_of_gt hgt t])
    rw [e1, e2]

/-- The `V` branch is continuous where `‖a‖ ≥ 1`. -/
theorem continuousOn_outA : ContinuousOn (fun p : I × V n => outA p.1 p.2) {p | 1 ≤ ‖p.2‖} := by
  have hsub : {p : I × V n | 1 ≤ ‖p.2‖} ⊆ {p | p.2 ≠ 0} := fun p hp => ne_zero_of_one_le hp
  refine ContinuousOn.mono ?_ hsub
  rw [continuousOn_iff_continuous_domRestrict]
  have e : ({p | p.2 ≠ 0} : Set (I × V n)).domRestrict (fun p : I × V n => outA p.1 p.2) =
      fun x => mcU (f := iota n) (scaleVo (muA x.1.2 x.1.1) (muA_pos x.2 x.1.1) ⟨x.1.2, x.2⟩) (muAI x.1.2 x.1.1) := by
    funext x
    have hx : (x : I × V n).2 ≠ 0 := x.2
    simp only [Set.domRestrict_apply, outA, hx, ↓reduceDIte]
  rw [e]
  have hmu : Continuous fun x : {p : I × V n | p.2 ≠ 0} => muA x.1.2 x.1.1 := by
    unfold muA
    exact (continuous_const.fun_sub
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).fun_add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).fun_mul
        (continuous_const.min ((continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).fun_inv₀
          fun x => norm_ne_zero_iff.2 x.2)))
  refine (mcMk (f := iota n)).continuous.comp (continuous_inr.comp (continuous_inr.comp ?_))
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp hmu).smul (continuous_snd.comp continuous_subtype_val)
  · exact Continuous.subtype_mk hmu _

theorem continuous_HgenA : Continuous fun p : I × V n => Hgen p.1 (.inr (.inl p.2)) := by
  show Continuous fun p : I × V n => if ‖p.2‖ ≤ 1 then mcA (f := iota n) p.2 else outA p.1 p.2
  refine continuous_if_le (continuous_norm.comp continuous_snd) continuous_const
    ((mcMk (f := iota n)).continuous.comp (continuous_inr.comp (continuous_inl.comp continuous_snd))).continuousOn
    continuousOn_outA ?_
  rintro ⟨t, a⟩ (ha : ‖a‖ = 1)
  have ha0 : a ≠ 0 := ne_zero_of_one_le ha.ge
  show mcA (f := iota n) a = outA t a
  simp only [outA, ha0, ↓reduceDIte]
  have e1 : scaleVo (muA a t) (muA_pos ha0 t) ⟨a, ha0⟩ = ⟨a, ha0⟩ :=
    Subtype.ext (by simp [scaleVo, muA_of_norm_one ha t])
  have e2 : muAI a t = 1 := Subtype.ext (by simp [muAI, muA_of_norm_one ha t])
  rw [e1, e2, mcU_one]; rfl

theorem continuous_HgenU : Continuous fun p : I × (Vo n × I) => Hgen p.1 (.inr (.inr p.2)) := by
  have hmu : Continuous fun p : I × (Vo n × I) => muU p.2.1 p.2.2 p.1 := by
    unfold muU
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).div
        ((continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).max
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
        fun p => (max_pos_U p.2.1 p.2.2).ne')
  show Continuous fun p : I × (Vo n × I) =>
    mcU (f := iota n) (scaleVo (muU p.2.1 p.2.2 p.1) (muU_pos _ _ _) p.2.1) (muUτ p.2.1 p.2.2 p.1)
  refine (mcMk (f := iota n)).continuous.comp (continuous_inr.comp (continuous_inr.comp ?_))
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp hmu).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  · exact Continuous.subtype_mk (hmu.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) _

theorem continuous_Hgen : Continuous fun p : I × (Unit ⊕ V n ⊕ (Vo n × I)) => Hgen p.1 p.2 := by
  have e : (fun p : I × (Unit ⊕ V n ⊕ (Vo n × I)) => Hgen p.1 p.2) =
      Sum.elim (fun _ => mcBase (f := iota n))
        (Sum.elim (fun p : I × V n => Hgen p.1 (.inr (.inl p.2)))
          (fun p : I × (Vo n × I) => Hgen p.1 (.inr (.inr p.2))) ∘
            (Homeomorph.prodSumDistrib (X := I) (Y := V n) (Z := Vo n × I))) ∘
        (Homeomorph.prodSumDistrib (X := I) (Y := Unit) (Z := V n ⊕ (Vo n × I))) := by
    funext ⟨t, g⟩
    rcases g with _ | a | q <;> rfl
  rw [e]
  exact (continuous_const.sumElim ((continuous_HgenA.sumElim continuous_HgenU).comp
    Homeomorph.prodSumDistrib.continuous)).comp Homeomorph.prodSumDistrib.continuous

/-! ### The deformation on `M(ι)` and the homotopy equivalence -/

/-- **The deformation** `I × M(ι) → M(ι)` (descended through the quotient, `I` locally compact). -/
def coneDef : C(I × MCone (iota n), MCone (iota n)) where
  toFun p := Quot.lift (Hgen p.1) (fun a b h => by
    cases h with
    | zero x => exact Hgen_zero_rel p.1 x
    | one x => exact Hgen_one_rel p.1 x) p.2
  continuous_toFun := (isQuotientMap_mcMk (f := iota n)).continuous_lift_prod_right continuous_Hgen

lemma mcU_congr {x x' : Vo n} {τ τ' : I} (hx : (x : V n) = x') (hτ : (τ : ℝ) = τ') :
    mcU (f := iota n) x τ = mcU (f := iota n) x' τ' := by
  obtain rfl := Subtype.ext hx
  obtain rfl := Subtype.ext hτ
  rfl

lemma real_smul_smul (a b : ℝ) (v : V n) : ((a : ℂ)) • ((b : ℂ)) • v = ((a * b : ℝ) : ℂ) • v := by
  rw [smul_smul, Complex.ofReal_mul]

lemma norm_real_smul {r : ℝ} (hr : 0 < r) (v : V n) : ‖((r : ℂ)) • v‖ = r * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

/-- At `t = 0` the deformation is the identity on generators. -/
theorem Hgen_zero (x : Unit ⊕ V n ⊕ (Vo n × I)) : Hgen 0 x = mcMk (f := iota n) x := by
  rcases x with ⟨⟩ | a | ⟨u, τ⟩
  · rfl
  · show (if ‖a‖ ≤ 1 then mcA (f := iota n) a else outA 0 a) = mcA (f := iota n) a
    by_cases ha : ‖a‖ ≤ 1
    · simp only [ha, ↓reduceIte]
    · have ha0 : a ≠ 0 := ne_zero_of_one_le (not_le.1 ha).le
      simp only [ha, ↓reduceIte, outA, ha0, ↓reduceDIte]
      rw [mcU_congr (x' := ⟨a, ha0⟩) (τ' := 1) (by simp [scaleVo, muA]) (by simp [muAI, muA]), mcU_one]
      rfl
  · show mcU (f := iota n) (scaleVo (muU u τ 0) (muU_pos u τ 0) u) (muUτ u τ 0) = mcU (f := iota n) u τ
    exact mcU_congr (by simp [scaleVo, muU]) (by simp [muUτ, muU])

/-- At `t = 1` the deformation is `s ∘ h` on generators. -/
theorem Hgen_one (x : Unit ⊕ V n ⊕ (Vo n × I)) :
    Hgen 1 x = sphSec (coneSph (mcMk (f := iota n) x)) := by
  rcases x with ⟨⟩ | a | ⟨u, τ⟩
  · rfl
  · show (if ‖a‖ ≤ 1 then mcA (f := iota n) a else outA 1 a) = sec0 a
    by_cases ha : ‖a‖ ≤ 1
    · simp only [ha, ↓reduceIte, sec0]
    · have ha0 : a ≠ 0 := ne_zero_of_one_le (not_le.1 ha).le
      have hmin : min 1 ‖a‖⁻¹ = ‖a‖⁻¹ := min_eq_right (inv_le_one_of_one_le₀ (not_le.1 ha).le)
      simp only [ha, ↓reduceIte, outA, ha0, ↓reduceDIte, sec0, secOut]
      exact mcU_congr (by simp [scaleVo, unitVo, muA, hmin]) (by simp [muAI, invI, muA])
  · show mcU (f := iota n) (scaleVo (muU u τ 1) (muU_pos u τ 1) u) (muUτ u τ 1) = sphSec (hU (u, τ))
    have hu0 : (u : V n) ≠ 0 := u.2
    have hun : 0 < ‖(u : V n)‖ := norm_pos_iff.2 hu0
    by_cases hτ : (τ : ℝ) = 0
    · have hτ' : τ = 0 := Subtype.ext hτ
      subst hτ'
      have h0 : muUτ u 0 1 = 0 := Subtype.ext (by simp [muUτ])
      have hinf : hU (u, 0) = OnePoint.infty := by simp [hU]
      rw [h0, mcU_zero, hinf]
      rfl
    · have hτp : 0 < (τ : ℝ) := lt_of_le_of_ne τ.2.1 (Ne.symm hτ)
      have hh : hU (u, τ) = ((((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n) : V n) := by
        simp only [hU, hτ, ↓reduceIte, Complex.ofReal_inv]
      rw [hh]
      show _ = sec0 ((((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n))
      have hnv : ‖(((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n)‖ = (τ : ℝ)⁻¹ * ‖(u : V n)‖ :=
        norm_real_smul (inv_pos.2 hτp) _
      by_cases hle : ‖(u : V n)‖ ≤ τ
      · have hmax : max ‖(u : V n)‖ τ = τ := max_eq_right hle
        have hv1 : ‖(((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n)‖ ≤ 1 := by
          rw [hnv, inv_mul_le_iff₀ hτp, mul_one]; exact hle
        simp only [sec0, hv1, ↓reduceIte]
        have e2 : muUτ u τ 1 = 1 := Subtype.ext (by
          simp only [muUτ, muU, hmax]; field_simp; simp)
        rw [e2, mcU_one]
        show mcA (f := iota n) ((((muU u τ 1 : ℝ)) : ℂ) • (u : V n)) = _
        simp only [muU, hmax]
        congr 2
        push_cast; ring
      · have hgt : (τ : ℝ) < ‖(u : V n)‖ := not_le.1 hle
        have hmax : max ‖(u : V n)‖ τ = ‖(u : V n)‖ := max_eq_left hgt.le
        have hv1 : ¬ ‖(((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n)‖ ≤ 1 := by
          rw [hnv, inv_mul_le_iff₀ hτp, mul_one]; exact hle
        have hv0 : (((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n) ≠ 0 := smul_ne_zero (by
          exact_mod_cast inv_ne_zero hτp.ne') hu0
        simp only [sec0, hv1, ↓reduceIte, secOut, hv0, ↓reduceDIte]
        have hinv : ‖(((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n)‖⁻¹ = (τ : ℝ) / ‖(u : V n)‖ := by
          rw [hnv]; field_simp
        have hmin : min 1 ‖(((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n)‖⁻¹ = (τ : ℝ) / ‖(u : V n)‖ := by
          rw [hinv]; exact min_eq_right ((div_le_one hun).2 hgt.le)
        refine mcU_congr ?_ ?_
        · show (((muU u τ 1 : ℝ)) : ℂ) • (u : V n) =
            ((‖(((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n)‖⁻¹ : ℝ) : ℂ) • ((((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n))
          rw [real_smul_smul, hinv]
          simp only [muU, hmax]
          congr 2
          field_simp
          simp
        · show muU u τ 1 * τ = min 1 ‖(((τ : ℝ)⁻¹ : ℝ) : ℂ) • (u : V n)‖⁻¹
          rw [hmin]; simp only [muU, hmax]; field_simp; simp

/-- **The deformation `id ≃ s ∘ h`** of `M(ι)`. -/
def coneHtpy : ContinuousMap.Homotopy (ContinuousMap.id (MCone (iota n))) (sphSec.comp coneSph) where
  toContinuousMap := coneDef
  map_zero_left x := by
    induction x using Quot.ind with
    | mk g => exact Hgen_zero g
  map_one_left x := by
    induction x using Quot.ind with
    | mk g => exact Hgen_one g

theorem coneSph_comp_sphSec : coneSph.comp sphSec = ContinuousMap.id (OnePoint (V n)) :=
  ContinuousMap.ext coneSph_sphSec

/-- **The cone-to-sphere map is a homotopy equivalence** `M(ℂⁿ ∖ 0 ↪ ℂⁿ) ≃ₕ (ℂⁿ)⁺`. -/
def coneSphHE : ContinuousMap.HomotopyEquiv (MCone (iota n)) (OnePoint (V n)) where
  toFun := coneSph
  invFun := sphSec
  left_inv := ⟨coneHtpy.symm⟩
  right_inv := by rw [coneSph_comp_sphSec]

end StableAdams.ArithmeticFractureSquare.DiskSphere
