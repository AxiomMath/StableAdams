module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.TreeDenominator
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.TreeFamily
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.SmashHomotopy
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.Equivariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coherent family on strings of higher-dimensional disk blocks (GL side)

Blocks `b : Fin n` of dimensions `i b`, block points `x b ∈ M(ι_{i b}) = Cone (ℂ^{i b} ∖ 0 ↪ ℂ^{i b})` with
radius `rad` and cone-to-sphere map `coneSph`; values in `(∏_b ℂ^{i b})⁺`.

* `genFD`, **`continuous_genFD`** (generic): the coordinate family `b ↦ (r_b / D_b) • coneSph (x b)` for any
  denominator continuous on the finite locus with `0 < D ≤ r` there;
* `blockR`, `blockD`, `blockE`, `blockF`: the multiplicative tree family with the block radii;
  **`continuous_blockF`**;
* **`blockF_lin`**: blockwise linear equivariance — for `g b ∈ GL_{i b}(ℂ)` acting on the block cones by `coneLin`
  (radius preserved, `rad_coneLin`; `coneSph` intertwined, `coneSph_lin`), the family intertwines the
  block-diagonal action with `∏_b g b` on `(∏_b ℂ^{i b})⁺`, at every box parameter (in particular for the compact
  unitary blocks `U(i b) ⊂ GL_{i b}`);
* `blockF_one`: the all-identity face is the blockwise cone-to-sphere map `b ↦ coneSph (x b)`.
-/

open Topology Filter unitInterval StableAdams.SimplicialSpaceRealization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (d : Fin n → ℕ)

/-- The block string space. -/
abbrev BStr := (b : Fin n) → MCone (iota (d b))

/-- The target vectors `∏_b ℂ^{d b}`. -/
abbrev BVec := (b : Fin n) → V (d b)

section gen

variable {P : Type*} [TopologicalSpace P] (D : BStr d × P → Fin n → ℝ)

open Classical in
/-- **The block coordinate family.** -/
def genFD (q : BStr d × P) : OnePoint (BVec d) :=
  if ∃ j, (rad (q.1 j) : ℝ) = 0 then OnePoint.infty
  else ((fun b => ((((rad (q.1 b) : ℝ) / D q b : ℝ) : ℂ)) • finPt (coneSph (q.1 b)) : BVec d) : OnePoint (BVec d))

lemma genFD_of_zero {q : BStr d × P} (h : ∃ j, (rad (q.1 j) : ℝ) = 0) : genFD d D q = OnePoint.infty := by
  simp only [genFD, h, ↓reduceIte]

lemma genFD_of_pos {q : BStr d × P} (h : ∀ j, (rad (q.1 j) : ℝ) ≠ 0) :
    genFD d D q = ((fun b => ((((rad (q.1 b) : ℝ) / D q b : ℝ) : ℂ)) • finPt (coneSph (q.1 b)) : BVec d) :
      OnePoint (BVec d)) := by
  have h' : ¬ ∃ j, (rad (q.1 j) : ℝ) = 0 := fun ⟨j, hj⟩ => h j hj
  simp only [genFD, h', ↓reduceIte]

/-- Convergence to `∞` from norms tending to infinity (generic, any proper normed space). -/
theorem tendsto_infty_of_norm' {W : Type*} [NormedAddCommGroup W] [ProperSpace W] {α : Type*} {l : Filter α}
    (g : α → OnePoint W) (h : ∀ R : ℝ, ∀ᶠ x in l, g x = OnePoint.infty ∨ ∃ v : W, g x = ↑v ∧ R < ‖v‖) :
    Tendsto g l (𝓝 OnePoint.infty) := by
  rw [tendsto_nhds]
  intro s hs hinf
  obtain ⟨-, hK⟩ := (OnePoint.isOpen_iff_of_mem hinf).1 hs
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  filter_upwards [h R] with x hx
  rcases hx with hx | ⟨v, hv, hRv⟩
  · show g x ∈ s
    rw [hx]; exact hinf
  · show g x ∈ s
    rw [hv]
    by_contra hns
    have : v ∈ ((↑) ⁻¹' s : Set W)ᶜ := hns
    exact absurd (hR v this) (not_le.2 hRv)

lemma coneSph_ne_infty {k : ℕ} (x : MCone (iota k)) (h : (rad x : ℝ) ≠ 0) : coneSph x ≠ OnePoint.infty :=
  coneSph_ne_of_rad x h

variable (hD : ∀ q : BStr d × P, (∀ j, (rad (q.1 j) : ℝ) ≠ 0) → ∀ k, ContinuousAt (fun q => D q k) q)
  (hpos : ∀ q : BStr d × P, (∀ j, (rad (q.1 j) : ℝ) ≠ 0) → ∀ k, 0 < D q k)
  (hle : ∀ q : BStr d × P, (∀ j, (rad (q.1 j) : ℝ) ≠ 0) → ∀ k, D q k ≤ rad (q.1 k))
include hD hpos hle

/-- **Continuity of the block coordinate family.** -/
theorem continuous_genFD : Continuous (genFD d D) := by
  classical
  have happ : ∀ j, Continuous fun p : BStr d × P => p.1 j := fun j => (continuous_apply j).comp continuous_fst
  have hr : ∀ k, Continuous fun p : BStr d × P => (rad (p.1 k) : ℝ) := fun k =>
    continuous_subtype_val.comp (rad.continuous.comp (happ k))
  rw [continuous_iff_continuousAt]
  rintro ⟨x, sg⟩
  by_cases hx : ∃ j, (rad (x j) : ℝ) = 0
  · obtain ⟨j0, hj0⟩ := hx
    rw [ContinuousAt, genFD_of_zero d D ⟨j0, hj0⟩]
    have hcj : Tendsto (fun p : BStr d × P => coneSph (p.1 j0)) (𝓝 (x, sg)) (𝓝 OnePoint.infty) := by
      rw [← coneSph_of_rad_zero _ hj0]
      exact (coneSph.continuous.comp (happ j0)).continuousAt
    refine tendsto_infty_of_norm' _ fun R => ?_
    filter_upwards [hcj (infty_nhd R)] with p hp
    rcases hp with hp | ⟨w, hw, hwR⟩
    · left
      have : (rad (p.1 j0) : ℝ) = 0 := by
        by_contra h; exact coneSph_ne_infty _ h hp
      exact genFD_of_zero d D ⟨j0, this⟩
    · by_cases hz : ∃ j, (rad (p.1 j) : ℝ) = 0
      · exact Or.inl (genFD_of_zero d D hz)
      · right
        push Not at hz
        refine ⟨_, genFD_of_pos d D hz, ?_⟩
        refine lt_of_lt_of_le hwR (le_trans ?_ (norm_le_pi_norm _ j0))
        have hw' : coneSph (p.1 j0) = ↑w := hw
        rw [hw', finPt_coe, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hdd := hpos p hz j0
        have hrr := lt_of_le_of_ne (rad (p.1 j0)).2.1 (hz j0).symm
        have hq : 1 ≤ (rad (p.1 j0) : ℝ) / D p j0 := (one_le_div hdd).2 (hle p hz j0)
        rw [abs_of_pos (div_pos hrr hdd)]
        nlinarith [norm_nonneg w]
  · push Not at hx
    have hopen : IsOpen {p : BStr d × P | ∀ j, (rad (p.1 j) : ℝ) ≠ 0} := by
      have : {p : BStr d × P | ∀ j, (rad (p.1 j) : ℝ) ≠ 0} = ⋂ j, {p : BStr d × P | (rad (p.1 j) : ℝ) ≠ 0} := by
        ext p; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (hr j) continuous_const
    have heq : genFD d D =ᶠ[𝓝 (x, sg)] fun p => ((fun b => ((((rad (p.1 b) : ℝ) / D p b : ℝ) : ℂ)) •
        finPt (coneSph (p.1 b)) : BVec d) : OnePoint (BVec d)) := by
      filter_upwards [hopen.mem_nhds hx] with p hp
      exact genFD_of_pos d D hp
    refine ContinuousAt.congr ?_ heq.symm
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    refine continuousAt_pi.2 fun k => ?_
    have hfin : ContinuousAt (fun p : BStr d × P => finPt (coneSph (p.1 k))) (x, sg) := by
      obtain ⟨w, hw⟩ : ∃ w : V (d k), coneSph (x k) = ↑w := by
        induction h : coneSph (x k) using OnePoint.rec with
        | infty => exact absurd h (coneSph_ne_infty _ (hx k))
        | coe w => exact ⟨w, rfl⟩
      have h1 : ContinuousAt (fun p : BStr d × P => coneSph (p.1 k)) (x, sg) :=
        (coneSph.continuous.comp (happ k)).continuousAt
      have h2 : ContinuousAt (finPt (W := V (d k))) (coneSph (x k)) := by rw [hw]; exact continuousAt_finPt w
      exact ContinuousAt.comp (g := finPt) (f := fun p : BStr d × P => coneSph (p.1 k)) h2 h1
    exact (Complex.continuous_ofReal.continuousAt.comp ((hr k).continuousAt.div (hD (x, sg) hx k)
      (hpos (x, sg) hx k).ne')).smul hfin

end gen

/-! ### The block tree family -/

section tree

variable (m : Fin n → ℕ) (C : (l : Fin n) → Fin (m l + 1) → Finset (Fin n)) (hmem : ∀ l i, l ∈ C l i)

/-- Block radii minima along the leaf paths. -/
def blockR (l : Fin n) (x : BStr d) (i : Fin (m l + 1)) : ℝ :=
  (C l i).inf' ⟨l, hmem l i⟩ fun j => (rad (x j) : ℝ)

def blockD (l : Fin n) (x : BStr d) (t : TreePar m) (i : Fin (m l)) : ℝ :=
  blockR d m C hmem l x i.succ + (t l i : ℝ) * (blockR d m C hmem l x i.castSucc - blockR d m C hmem l x i.succ)

def blockE (q : BStr d × TreePar m) (l : Fin n) : ℝ :=
  effDen (blockR d m C hmem l q.1) (blockD d m C hmem l q.1 q.2)

/-- **The block tree family.** -/
def blockF : BStr d × TreePar m → OnePoint (BVec d) := genFD d (blockE d m C hmem)

variable (hmono : ∀ l (i : Fin (m l)), C l i.castSucc ⊆ C l i.succ) (hzero : ∀ l, C l 0 = {l})

lemma blockR_pos (l : Fin n) {x : BStr d} (hx : ∀ j, (rad (x j) : ℝ) ≠ 0) (i : Fin (m l + 1)) :
    0 < blockR d m C hmem l x i :=
  (Finset.lt_inf'_iff _).2 fun j _ => lt_of_le_of_ne (rad (x j)).2.1 (hx j).symm

include hzero in
lemma blockR_zero (l : Fin n) (x : BStr d) : blockR d m C hmem l x 0 = rad (x l) := by
  unfold blockR
  simp only [hzero l, Finset.inf'_singleton]

include hmono in
theorem blockAdm (l : Fin n) {x : BStr d} (hx : ∀ j, (rad (x j) : ℝ) ≠ 0) (t : TreePar m) :
    PathAdm (blockR d m C hmem l x) (blockD d m C hmem l x t) := by
  have hanti : ∀ i : Fin (m l), blockR d m C hmem l x i.succ ≤ blockR d m C hmem l x i.castSucc :=
    fun i => Finset.inf'_mono _ (hmono l i) _
  refine ⟨fun i => blockR_pos d m C hmem l hx i, fun i => ⟨?_, ?_⟩⟩
  · have := mul_nonneg (t l i).2.1 (sub_nonneg.2 (hanti i))
    unfold blockD; linarith
  · have := mul_le_of_le_one_left (sub_nonneg.2 (hanti i)) (t l i).2.2
    unfold blockD; linarith

include hmono hzero

theorem continuous_blockF : Continuous (blockF d m C hmem) := by
  have hR : ∀ l i, Continuous fun q : BStr d × TreePar m => blockR d m C hmem l q.1 i := fun l i =>
    Continuous.finset_inf'_apply _ fun j _ =>
      continuous_subtype_val.comp (rad.continuous.comp ((continuous_apply j).comp continuous_fst))
  have hDc : ∀ l i, Continuous fun q : BStr d × TreePar m => blockD d m C hmem l q.1 q.2 i := by
    intro l i
    unfold blockD
    have ht : Continuous fun q : BStr d × TreePar m => ((q.2 l i : I) : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply i).comp ((continuous_apply l).comp continuous_snd))
    exact (hR l _).add (ht.mul ((hR l _).sub (hR l _)))
  refine continuous_genFD d (blockE d m C hmem) (fun q hq l => ?_) (fun q hq l => ?_) (fun q hq l => ?_)
  · unfold blockE effDen
    refine ((hR l 0).continuousAt).mul ?_
    refine tendsto_finsetProd _ fun i _ => ?_
    exact ((hDc l i).continuousAt).div (hR l _).continuousAt (blockR_pos d m C hmem l hq _).ne'
  · exact effDen_pos (blockAdm d m C hmem hmono l hq q.2)
  · have := effDen_le (blockAdm d m C hmem hmono l hq q.2)
    rwa [blockR_zero d m C hmem hzero] at this

/-- **Blockwise linear (in particular compact unitary) equivariance** at every box parameter. -/
theorem blockF_lin (g : (b : Fin n) → (V (d b)) ≃L[ℂ] (V (d b))) (x : BStr d) (t : TreePar m) :
    blockF d m C hmem (fun b => coneLin (g b) (x b), t) =
      OnePoint.map (fun w : BVec d => fun b => g b (w b)) (blockF d m C hmem (x, t)) := by
  have hrad : ∀ b, rad (coneLin (g b) (x b)) = rad (x b) := fun b => rad_coneLin (g b) (x b)
  have hE : blockE d m C hmem (fun b => coneLin (g b) (x b), t) = blockE d m C hmem (x, t) := by
    funext l
    have : blockR d m C hmem l (fun b => coneLin (g b) (x b)) = blockR d m C hmem l x :=
      funext fun i => by unfold blockR; simp only [hrad]
    unfold blockE blockD
    rw [this]
  by_cases h : ∃ j, (rad (x j) : ℝ) = 0
  · obtain ⟨j, hj⟩ := h
    rw [blockF, genFD_of_zero d _ (q := (fun b => coneLin (g b) (x b), t)) ⟨j, by rw [hrad]; exact hj⟩,
      genFD_of_zero d _ (q := (x, t)) ⟨j, hj⟩]
    rfl
  · push Not at h
    have h' : ∀ j, (rad ((fun b => coneLin (g b) (x b)) j) : ℝ) ≠ 0 := fun j => by rw [hrad]; exact h j
    rw [blockF, genFD_of_pos d _ (q := (fun b => coneLin (g b) (x b), t)) h', genFD_of_pos d _ (q := (x, t)) h]
    show (OnePoint.some _ : OnePoint (BVec d)) = OnePoint.some _
    congr 1
    funext b
    have hc : coneSph (coneLin (g b) (x b)) = sphLin (g b) (coneSph (x b)) := coneSph_lin (g b) (x b)
    obtain ⟨w, hw⟩ : ∃ w : V (d b), coneSph (x b) = ↑w := by
      induction hh : coneSph (x b) using OnePoint.rec with
      | infty => exact absurd hh (coneSph_ne_infty _ (h b))
      | coe w => exact ⟨w, rfl⟩
    simp only [hE, hrad, hc, hw]
    show _ • finPt ((g b w : V (d b)) : OnePoint (V (d b))) = g b (_ • finPt (w : OnePoint (V (d b))))
    rw [finPt_coe, finPt_coe, map_smul]

/-- The all-identity face: the blockwise cone-to-sphere map. -/
theorem blockF_one {x : BStr d} (hx : ∀ j, (rad (x j) : ℝ) ≠ 0) :
    blockF d m C hmem (x, fun _ _ => 1) = ((fun b => finPt (coneSph (x b)) : BVec d) : OnePoint (BVec d)) := by
  rw [blockF, genFD_of_pos d _ (q := (x, fun _ _ => 1)) hx]
  congr 1
  funext l
  have h : ∀ i : Fin (m l), blockD d m C hmem l x (fun _ _ => 1) i / blockR d m C hmem l x i.castSucc = 1 := by
    intro i
    unfold blockD
    simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact div_self (blockR_pos d m C hmem l hx _).ne'
  have hE : blockE d m C hmem (x, fun _ _ => 1) l = rad (x l) := by
    unfold blockE effDen
    simp only [h, Finset.prod_const_one, mul_one]
    exact blockR_zero d m C hmem hzero l x
  rw [hE, div_self (hx l), Complex.ofReal_one, one_smul]

end tree

end StableAdams.ArithmeticFractureSquare.Coherent
