module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.Coordinates
import all Mathlib.Analysis.Complex.Norm
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Topology.Compactness.CompactlyCoherentSpace
import all Mathlib.Topology.Defs.Filter
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coordinate homotopy from `h_D ∘ τ̃` to the smash of the cone-to-sphere maps

For factors `X` with continuous `c : X → (ℂ)⁺` and `r : X → I` such that `r x = 0 ↔ c x = ∞`:

* **`htpyF`**, **`continuous_htpyF`**: `F(x, σ)_k = (r(x_k) / ((1 - σ) μ + σ r(x_k))) · c(x_k)` with `μ = min_j r(x_j)`
  (`∞` if some `r(x_j) = 0`) is continuous on `(Fin (m+1) → X) × I`. Near a vanishing radial coordinate the factor
  `r_k / (…) ≥ 1` gives `‖F‖ ≥ ‖c(x_{j₀})‖ → ∞`; only the continuity of `c` on the actual quotient cone is used;
  `htpyF_zero`, `htpyF_one`: the endpoints;
* `smashF`: its descent to the k-product smash (`I` locally compact);
* `rad`: the radial coordinate of the quotient cone `M(ι)` (`∗ ↦ 0`, `a ↦ 1`, `(u, τ) ↦ τ`); `cE`, `rE`: the two
  coordinates on the factor `Cone (ℂ ∖ 0 ↪ ℂ)`; **`tauHtpy m`** the instance on
  `⋀_{j ≤ m} Cone (ℂ ∖ 0 ↪ ℂ)`;
* **`dXr_tau_eq_htpy`**: at `σ = 0` it is the realized `h_D ∘ τ̃` of the literal `sphereTauHom`:
  `dXr m (fXr τ̃ x) = tauHtpy m (EReal m x, 0)` for every `x ∈ |E^{m+1}(ℂ)^{an}|`.
-/

open Topology Filter unitInterval CompactCoherentification StableAdams.AlgebraicPermutativeCategories
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

/-- The finite part of a point of `V⁺` (`0` at `∞`). -/
def finPt {W : Type*} [Zero W] (p : OnePoint W) : W := OnePoint.elim p 0 id

@[simp] lemma finPt_coe {W : Type*} [Zero W] (w : W) : finPt (w : OnePoint W) = w := rfl

lemma continuousAt_finPt {W : Type*} [Zero W] [TopologicalSpace W] (w : W) :
    ContinuousAt finPt (w : OnePoint W) := by
  rw [ContinuousAt, OnePoint.nhds_coe_eq, Filter.tendsto_map'_iff]
  exact tendsto_id

lemma norm_fin1 (w : Fin 1 → ℂ) : ‖w‖ = ‖w 0‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Fin.fin_one_eq_zero i]
  · exact norm_le_pi_norm w 0


/-! ### The coordinate homotopy on a product of cones -/

section htpy

variable {X : Type*} [TopologicalSpace X] (c : C(X, OnePoint (Fin 1 → ℂ))) (r : C(X, I)) {m : ℕ}

/-- `μ = min_j r(x_j)`. -/
def muR (x : Fin (m + 1) → X) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j => (r (x j) : ℝ)

/-- The interpolated denominator `(1 - sg) μ + sg r(x_k)`. -/
def denR (x : Fin (m + 1) → X) (sg : I) (k : Fin (m + 1)) : ℝ := (1 - sg) * muR r x + sg * r (x k)

lemma muR_le (x : Fin (m + 1) → X) (k : Fin (m + 1)) : muR r x ≤ r (x k) :=
  Finset.inf'_le _ (Finset.mem_univ k)

lemma muR_pos {x : Fin (m + 1) → X} (h : ∀ j, (r (x j) : ℝ) ≠ 0) : 0 < muR r x :=
  (Finset.lt_inf'_iff _).2 fun j _ => lt_of_le_of_ne (r (x j)).2.1 (h j).symm

lemma denR_le (x : Fin (m + 1) → X) (sg : I) (k : Fin (m + 1)) : denR r x sg k ≤ r (x k) := by
  have h1 : (0 : ℝ) ≤ 1 - sg := sub_nonneg.2 sg.2.2
  have := mul_le_mul_of_nonneg_left (muR_le r x k) h1
  unfold denR; nlinarith

lemma denR_pos {x : Fin (m + 1) → X} (h : ∀ j, (r (x j) : ℝ) ≠ 0) (sg : I) (k : Fin (m + 1)) :
    0 < denR r x sg k := by
  have hμ := muR_pos r h
  have hk := lt_of_le_of_ne (r (x k)).2.1 (h k).symm
  have h0 : (0 : ℝ) ≤ sg := sg.2.1
  have h1 : (sg : ℝ) ≤ 1 := sg.2.2
  unfold denR
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · rw [← h0']; simpa using hμ
  · nlinarith [mul_pos h0' hk, mul_nonneg (sub_nonneg.2 h1) hμ.le]

open Classical in
/-- **The coordinate homotopy** `F(x, sg)_k = (r(x_k) / ((1 - sg) μ + sg r(x_k))) · c(x_k)`, `∞` if some `r(x_j) = 0`. -/
def htpyF (p : (Fin (m + 1) → X) × I) : OnePoint (Fin (m + 1) → ℂ) :=
  if ∃ j, (r (p.1 j) : ℝ) = 0 then OnePoint.infty
  else ((fun k => (((r (p.1 k) : ℝ) / denR r p.1 p.2 k : ℝ) : ℂ) * finPt (c (p.1 k)) 0 : Fin (m + 1) → ℂ) :
    OnePoint (Fin (m + 1) → ℂ))

lemma htpyF_of_zero {p : (Fin (m + 1) → X) × I} (h : ∃ j, (r (p.1 j) : ℝ) = 0) :
    htpyF c r p = OnePoint.infty := by
  simp only [htpyF, h, ↓reduceIte]

lemma htpyF_of_pos {p : (Fin (m + 1) → X) × I} (h : ∀ j, (r (p.1 j) : ℝ) ≠ 0) :
    htpyF c r p = ((fun k => (((r (p.1 k) : ℝ) / denR r p.1 p.2 k : ℝ) : ℂ) * finPt (c (p.1 k)) 0 :
      Fin (m + 1) → ℂ) : OnePoint (Fin (m + 1) → ℂ)) := by
  have h' : ¬ ∃ j, (r (p.1 j) : ℝ) = 0 := fun ⟨j, hj⟩ => h j hj
  simp only [htpyF, h', ↓reduceIte]

/-- The neighbourhoods `{∞} ∪ {‖w‖ > R}` of `∞` (generic). -/
lemma infty_nhd {W : Type*} [NormedAddCommGroup W] [ProperSpace W] (R : ℝ) :
    {q : OnePoint W | q = OnePoint.infty ∨ ∃ w : W, q = ↑w ∧ R < ‖w‖} ∈ 𝓝 (OnePoint.infty : OnePoint W) := by
  have hpre : ((↑) ⁻¹' {q : OnePoint W | q = OnePoint.infty ∨ ∃ w : W, q = ↑w ∧ R < ‖w‖} : Set W) =
      {w | R < ‖w‖} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, OnePoint.coe_ne_infty, false_or]
    exact ⟨fun ⟨w', hw', h⟩ => (OnePoint.coe_injective hw') ▸ h, fun h => ⟨w, rfl, h⟩⟩
  refine IsOpen.mem_nhds ((OnePoint.isOpen_iff_of_mem' (Or.inl rfl)).2 ⟨?_, ?_⟩) (Or.inl rfl)
  · rw [hpre]
    have : ({w : W | R < ‖w‖} : Set W)ᶜ = Metric.closedBall 0 R := by
      ext w; simp
    rw [this]; exact isCompact_closedBall 0 R
  · rw [hpre]; exact isOpen_lt continuous_const continuous_norm

/-- The endpoint `σ = 0`: `F(x, 0)_k = (r(x_k) / μ) · c(x_k)`. -/
lemma htpyF_zero {x : Fin (m + 1) → X} (h : ∀ j, (r (x j) : ℝ) ≠ 0) :
    htpyF c r (x, 0) = ((fun k => (((r (x k) : ℝ) / muR r x : ℝ) : ℂ) * finPt (c (x k)) 0 : Fin (m + 1) → ℂ) :
      OnePoint (Fin (m + 1) → ℂ)) := by
  rw [htpyF_of_pos c r (p := (x, 0)) h]
  simp [denR]

/-- The endpoint `σ = 1`: `F(x, 1)_k = c(x_k)`. -/
lemma htpyF_one {x : Fin (m + 1) → X} (h : ∀ j, (r (x j) : ℝ) ≠ 0) :
    htpyF c r (x, 1) = ((fun k => finPt (c (x k)) 0 : Fin (m + 1) → ℂ) : OnePoint (Fin (m + 1) → ℂ)) := by
  rw [htpyF_of_pos c r (p := (x, 1)) h]
  congr 1
  funext k
  have hk : (r (x k) : ℝ) ≠ 0 := h k
  simp [denR, div_self hk]

variable (hc0 : ∀ x, (r x : ℝ) = 0 → c x = OnePoint.infty) (hc1 : ∀ x, (r x : ℝ) ≠ 0 → c x ≠ OnePoint.infty)
include hc0 hc1

theorem continuous_htpyF : Continuous (htpyF c r (m := m)) := by
  classical
  have happ : ∀ j, Continuous fun p : (Fin (m + 1) → X) × I => p.1 j := fun j =>
    (continuous_apply j).comp continuous_fst
  have hr : ∀ k, Continuous fun p : (Fin (m + 1) → X) × I => (r (p.1 k) : ℝ) := fun k =>
    continuous_subtype_val.comp (r.continuous.comp (happ k))
  rw [continuous_iff_continuousAt]
  rintro ⟨x, sg⟩
  by_cases hx : ∃ j, (r (x j) : ℝ) = 0
  · obtain ⟨j0, hj0⟩ := hx
    rw [ContinuousAt, htpyF_of_zero c r ⟨j0, hj0⟩]
    have hcj : Tendsto (fun p : (Fin (m + 1) → X) × I => c (p.1 j0)) (𝓝 (x, sg)) (𝓝 OnePoint.infty) := by
      rw [← hc0 _ hj0]
      exact (c.continuous.comp (happ j0)).continuousAt
    refine tendsto_infty_of_norm (n := m + 1) _ fun R => ?_
    filter_upwards [hcj (infty_nhd R)] with p hp
    rcases hp with hp | ⟨w, hw, hwR⟩
    · left
      have : (r (p.1 j0) : ℝ) = 0 := by
        by_contra h; exact hc1 _ h hp
      exact htpyF_of_zero c r ⟨j0, this⟩
    · have hw' : c (p.1 j0) = ↑w := hw
      by_cases hz : ∃ j, (r (p.1 j) : ℝ) = 0
      · exact Or.inl (htpyF_of_zero c r hz)
      · right
        push Not at hz
        refine ⟨_, htpyF_of_pos c r hz, ?_⟩
        refine lt_of_lt_of_le hwR (le_trans ?_ (norm_le_pi_norm _ j0))
        rw [hw', finPt_coe, norm_fin1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hd := denR_pos r hz p.2 j0
        have hrr := lt_of_le_of_ne (r (p.1 j0)).2.1 (hz j0).symm
        have hq : 1 ≤ (r (p.1 j0) : ℝ) / denR r p.1 p.2 j0 := (one_le_div hd).2 (denR_le r p.1 p.2 j0)
        rw [abs_of_pos (div_pos hrr hd)]
        nlinarith [norm_nonneg (w 0)]
  · push Not at hx
    have hopen : IsOpen {p : (Fin (m + 1) → X) × I | ∀ j, (r (p.1 j) : ℝ) ≠ 0} := by
      have : {p : (Fin (m + 1) → X) × I | ∀ j, (r (p.1 j) : ℝ) ≠ 0} =
          ⋂ j, {p : (Fin (m + 1) → X) × I | (r (p.1 j) : ℝ) ≠ 0} := by ext p; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (hr j) continuous_const
    have heq : htpyF c r =ᶠ[𝓝 (x, sg)] fun p => ((fun k => (((r (p.1 k) : ℝ) / denR r p.1 p.2 k : ℝ) : ℂ) *
        finPt (c (p.1 k)) 0 : Fin (m + 1) → ℂ) : OnePoint (Fin (m + 1) → ℂ)) := by
      filter_upwards [hopen.mem_nhds hx] with p hp
      exact htpyF_of_pos c r hp
    refine ContinuousAt.congr ?_ heq.symm
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    refine continuousAt_pi.2 fun k => ?_
    have hmu : ContinuousAt (fun p : (Fin (m + 1) → X) × I => muR r p.1) (x, sg) :=
      (Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ => hr j).continuousAt
    have hsg : ContinuousAt (fun p : (Fin (m + 1) → X) × I => (p.2 : ℝ)) (x, sg) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    have hden : ContinuousAt (fun p : (Fin (m + 1) → X) × I => denR r p.1 p.2 k) (x, sg) :=
      ((continuousAt_const.sub hsg).mul hmu).add (hsg.mul (hr k).continuousAt)
    have hfin : ContinuousAt (fun p : (Fin (m + 1) → X) × I => finPt (c (p.1 k)) 0) (x, sg) := by
      obtain ⟨w, hw⟩ : ∃ w : Fin 1 → ℂ, c (x k) = ↑w := by
        induction h : c (x k) using OnePoint.rec with
        | infty => exact absurd h (hc1 _ (hx k))
        | coe w => exact ⟨w, rfl⟩
      have h1 : ContinuousAt (fun p : (Fin (m + 1) → X) × I => c (p.1 k)) (x, sg) :=
        (c.continuous.comp (happ k)).continuousAt
      have h2 : ContinuousAt (finPt (W := Fin 1 → ℂ)) (c (x k)) := by rw [hw]; exact continuousAt_finPt w
      exact (continuous_apply 0).continuousAt.comp (ContinuousAt.comp (g := finPt) (f := fun p : (Fin (m + 1) → X) × I => c (p.1 k)) h2 h1)
    exact (Complex.continuous_ofReal.continuousAt.comp ((hr k).continuousAt.div hden
      (denR_pos r hx sg k).ne')).mul hfin

/-- **The coordinate homotopy on the k-product smash**, for factors whose basepoint has radial coordinate `0`. -/
def smashF {x₀ : X} (h0 : (r x₀ : ℝ) = 0) :
    C(KSmash (fun _ : Fin (m + 1) => X) (fun _ => x₀) × I, OnePoint (Fin (m + 1) → ℂ)) := by
  let G0 : KProd (fun _ : Fin (m + 1) => X) × I → OnePoint (Fin (m + 1) → ℂ) := fun p =>
    htpyF c r ((CompactCoherentification.mk _).symm p.1, p.2)
  have hG0 : Continuous G0 := (continuous_htpyF c r hc0 hc1).comp
    ((continuous_mk_symm.comp continuous_fst).prodMk continuous_snd)
  let G : KSmash (fun _ : Fin (m + 1) => X) (fun _ => x₀) × I → OnePoint (Fin (m + 1) → ℂ) := fun p =>
    Quotient.liftOn p.1 (fun z => G0 (z, p.2)) fun a b hab => by
      rcases hab with hab | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      · show G0 (a, p.2) = G0 (b, p.2)
        rw [show a = b from (CompactCoherentification.mk _).symm.injective hab]
      · show htpyF c r _ = htpyF c r _
        have hi' : (r (((CompactCoherentification.mk (Fin (m + 1) → X)).symm a) i) : ℝ) = 0 := by
          have : ((CompactCoherentification.mk (Fin (m + 1) → X)).symm a) i = x₀ := hi
          rw [this]; exact h0
        have hj' : (r (((CompactCoherentification.mk (Fin (m + 1) → X)).symm b) j) : ℝ) = 0 := by
          have : ((CompactCoherentification.mk (Fin (m + 1) → X)).symm b) j = x₀ := hj
          rw [this]; exact h0
        rw [htpyF_of_zero c r ⟨i, hi'⟩, htpyF_of_zero c r ⟨j, hj'⟩]
  exact ⟨G, isQuotientMap_quotient_mk'.continuous_lift_prod_left (g := G) hG0⟩

lemma smashF_mk {x₀ : X} (h0 : (r x₀ : ℝ) = 0) (a : Fin (m + 1) → X) (sg : I) :
    smashF c r hc0 hc1 h0 (KSmash.mk _ _ a, sg) = htpyF c r (a, sg) := (rfl)

end htpy

/-! ### The radial coordinate of `M(ι)` -/

open StableAdams.SimplicialSpaceRealization (MCone mcBase mcA mcU mcMk MRel)

variable {n : ℕ}

/-- The radial coordinate on generators: `∗ ↦ 0`, `a ↦ 1`, `(u, τ) ↦ τ`. -/
def radGen : Unit ⊕ V n ⊕ (Vo n × I) → I
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (_, τ)) => τ

/-- **The radial coordinate** `M(ι) → I`. -/
def rad : C(MCone (iota n), I) where
  toFun := Quot.lift radGen fun a b h => by
    cases h with
    | zero x => rfl
    | one x => rfl
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨continuous_const, ?_⟩⟩
    exact continuous_snd

lemma coneSph_of_rad_zero (x : MCone (iota n)) (h : (rad x : ℝ) = 0) : coneSph x = OnePoint.infty := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | a | ⟨u, τ⟩
  · rfl
  · exact absurd h one_ne_zero
  · exact ite_eq_left_iff.2 fun h' => absurd h h'

lemma coneSph_ne_of_rad (x : MCone (iota n)) (h : (rad x : ℝ) ≠ 0) : coneSph x ≠ OnePoint.infty := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | a | ⟨u, τ⟩
  · exact absurd rfl h
  · exact OnePoint.coe_ne_infty _
  · show hU (u, τ) ≠ _
    rw [show hU (u, τ) = ↑((((τ : ℝ))⁻¹ : ℂ) • (u : V n)) from ite_eq_right_iff.2 fun h' => absurd h' h]
    exact OnePoint.coe_ne_infty _

/-! ### The factors `Cone (ℂ ∖ 0 ↪ ℂ)` of `|E^{m+1}|` -/

/-- The sphere coordinate of a factor. -/
def cE : C(Cone (punctIncl 1), OnePoint (Fin 1 → ℂ)) :=
  ⟨fun x => coneSph (n := 1) ((mconeHomeo (punctIncl 1)).symm x),
    (coneSph (n := 1)).continuous.comp (mconeHomeo (punctIncl 1)).symm.continuous⟩

/-- The radial coordinate of a factor. -/
def rE : C(Cone (punctIncl 1), I) :=
  ⟨fun x => rad (n := 1) ((mconeHomeo (punctIncl 1)).symm x),
    (rad (n := 1)).continuous.comp (mconeHomeo (punctIncl 1)).symm.continuous⟩

lemma rE_tip : (rE (Cone.tip (punctIncl 1)) : ℝ) = 0 := by
  show (rad (n := 1) ((mconeHomeo (punctIncl 1)).symm (mconeHomeo (punctIncl 1) mcBase)) : ℝ) = 0
  rw [Homeomorph.symm_apply_apply]; rfl

/-- **The homotopy `h_D ∘ τ̃ ≃ ⋀ coneSph`** on the smash of cones, in the coordinates above. -/
def tauHtpy (m : ℕ) :
    C(KSmash (fun _ : Fin (m + 1) => Cone (punctIncl 1)) (fun _ => Cone.tip _) × I, OnePoint (Fin (m + 1) → ℂ)) :=
  smashF cE rE (fun _ h => coneSph_of_rad_zero _ h) (fun _ h => coneSph_ne_of_rad _ h) rE_tip

/-! ### The endpoint `σ = 0` is the realized `h_D ∘ τ̃` -/

section endpoint

variable {s : SimplexCategory}

/-- The factor of a generator. -/
abbrev eFac (y : DCompl 1 s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : Cone (punctIncl 1) :=
  mconeHomeo (punctIncl 1) (StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl 1) s (Sum.inr (dKappa s y), t))

lemma rE_eFac (y : DCompl 1 s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    rE (eFac y t) = StableAdams.SimplicialSpaceRealization.tau (eLab y) t := by
  show rad (n := 1) ((mconeHomeo (punctIncl 1)).symm (mconeHomeo (punctIncl 1) _)) = _
  rw [Homeomorph.symm_apply_apply]
  rcases y with a | ⟨l, v⟩
  · exact (tau_lab1 t).symm
  · rfl

lemma cE_eFac (y : DCompl 1 s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (h : (rE (eFac y t) : ℝ) ≠ 0) :
    (((rE (eFac y t) : ℝ) : ℂ)) * finPt (cE (eFac y t)) 0 = eVec y := by
  have hc : cE (eFac y t) = coneSph (n := 1) ((mconeHomeo (punctIncl 1)).symm (eFac y t)) := rfl
  rw [hc, Homeomorph.symm_apply_apply]
  rw [rE_eFac] at h ⊢
  rcases y with a | ⟨l, v⟩
  · show ((StableAdams.SimplicialSpaceRealization.tau (lab1 s) t : ℝ) : ℂ) * finPt ((a : Fin 1 → ℂ) : OnePoint (Fin 1 → ℂ)) 0 = a 0
    rw [tau_lab1]
    simp
  · show (((StableAdams.SimplicialSpaceRealization.tau l.1 t : I) : ℝ) : ℂ) * finPt (hU (n := 1) (v, StableAdams.SimplicialSpaceRealization.tau l.1 t)) 0 =
      (v : Fin 1 → ℂ) 0
    rw [show hU (n := 1) (v, StableAdams.SimplicialSpaceRealization.tau l.1 t) =
      ↑((((StableAdams.SimplicialSpaceRealization.tau l.1 t : I) : ℝ)⁻¹ : ℂ) • (v : Fin 1 → ℂ)) from ite_eq_right_iff.2 fun h' => absurd h' h,
      finPt_coe, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h), one_mul]

lemma muR_eFac {m : ℕ} (y : Fin (m + 1) → DCompl 1 s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    muR rE (fun j => eFac (y j) t) = (muE y t : ℝ) := by
  apply le_antisymm
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j => StableAdams.SimplicialSpaceRealization.tau (eLab (y j)) t
    rw [muE, hj]
    exact (muR_le rE _ j).trans (by rw [rE_eFac])
  · refine Finset.le_inf' _ _ fun j _ => ?_
    rw [rE_eFac]
    exact (Finset.inf'_le (fun j => StableAdams.SimplicialSpaceRealization.tau (eLab (y j)) t) (Finset.mem_univ j) : _)

lemma tau_base_val {m : ℕ} :
    (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from fXAn (sphereTauHom SpecC)
      (show PEN.XP (m + 1) (op s) from (EPowHomeo s m).symm (.inl ()))) = (DPtHomeo (m + 1) s).symm (.inl ()) := by
  apply Subtype.ext
  show ((EPowHomeo s m).symm (.inl ())).1 ≫ ((iterTau SpecC m).app s).hom = _
  have h1 : ((EPowHomeo s m).symm (.inl ())).1 = coprod.inl := SplitSimplicial.powPtCoord_symm_base _ _ _
  rw [DPt_base_val]
  have := ((iterTau SpecC m).app s).base
  refine Eq.trans ?_ this
  exact congrArg (· ≫ ((iterTau SpecC m).app s).hom) h1

/-- **At `σ = 0` the homotopy is the realized `h_D ∘ τ̃`**: for every point `x` of `|E^{m+1}(ℂ)^{an}|`,
`h_D(τ̃ x) = tauHtpy (EReal x, 0)`. -/
theorem dXr_tau_eq_htpy (m : ℕ) (x : enBlock.Xr (m + 1)) :
    dXr m (BlockPres.fXr (sphereTauHom SpecC) enBlock dglBlock (m + 1) x) = tauHtpy m (EReal m x, 0) := by
  obtain ⟨s, p, t, rfl⟩ := enBlock.mkR_surjective x
  rw [BlockPres.fXr_mk]
  obtain ⟨q, rfl⟩ : ∃ q, (EPowHomeo s m).symm q = p := (EPowHomeo s m).symm.surjective p
  rcases q with ⟨⟩ | y
  · show dSph (m + 1) (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s
        (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from fXAn (sphereTauHom SpecC)
          (show PEN.XP (m + 1) (op s) from (EPowHomeo s m).symm (.inl ()))) t)) =
      tauHtpy m (EReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s ((EPowHomeo s m).symm (.inl ())) t)), 0)
    rw [tau_base_val, dSph_mk, DConeHomeo_symm,
      EReal_mk s _ t (fun _ => Sum.inl ()) (EConeHomeo_base s)]
    show OnePoint.infty = htpyF cE rE (fun _ => mconeHomeo (punctIncl 1) mcBase, 0)
    refine (htpyF_of_zero cE rE ⟨0, ?_⟩).symm
    exact rE_tip
  · show dSph (m + 1) (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s
        (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from fXAn (sphereTauHom SpecC)
          (show PEN.XP (m + 1) (op s) from (EPowHomeo s m).symm (.inr y))) t)) =
      tauHtpy m (EReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s ((EPowHomeo s m).symm (.inr y)) t)), 0)
    rw [dSph_tau_mk, EReal_mk s _ t (fun j => Sum.inr (dKappa s (y j))) (EConeHomeo_tuple s y)]
    show _ = htpyF cE rE (fun j => eFac (y j) t, 0)
    by_cases hμ : (muE y t : ℝ) = 0
    · simp only [hμ, ↓reduceIte]
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j => StableAdams.SimplicialSpaceRealization.tau (eLab (y j)) t
      refine (htpyF_of_zero cE rE ⟨j, ?_⟩).symm
      show (rE (eFac (y j) t) : ℝ) = 0
      rw [rE_eFac, ← hj]; exact hμ
    · simp only [hμ, ↓reduceIte]
      have hpos : ∀ j, (rE (eFac (y j) t) : ℝ) ≠ 0 := fun j => by
        have h1 := muR_le rE (fun j => eFac (y j) t) j
        rw [muR_eFac] at h1
        have h2 : (0 : ℝ) < muE y t := lt_of_le_of_ne (muE y t).2.1 (Ne.symm hμ)
        exact (lt_of_lt_of_le h2 h1).ne'
      rw [htpyF_zero cE rE hpos, muR_eFac]
      congr 1
      funext k
      rw [Pi.smul_apply, smul_eq_mul, tauVec, ← cE_eFac (y k) t (hpos k), Complex.ofReal_div, div_eq_mul_inv]
      ring

end endpoint

end StableAdams.ArithmeticFractureSquare.DiskSphere
