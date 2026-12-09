module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicSheaf
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.H1UniformBound
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Meromorphic functions with a single prescribed pole (Forster, Thm. 14.12)

On a compact Hausdorff one-dimensional complex manifold `X` there is a bound `n` such that for every
point `a` there is a function `F`, holomorphic on `X \ {a}`, with `‖F x‖ → ∞` as `x → a`, which near
`a` is a holomorphic function plus a principal part `∑_{k ≤ M} c_k (z - z(a))^{-(k+1)}` in the chart at
`a`, with `c_M ≠ 0` and `M ≤ n`.

Proof: on the two-set cover `{chart source, X \ {a}}` the principal parts `(z - z(a))^{-(k+1)}`,
`k ≤ n`, are holomorphic cocycles; by `h1_dim_bound` a nontrivial combination of them is a
coboundary. Taking the shortest such combination makes its top coefficient nonzero.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The principal part `(z - z(a))^{-(k+1)}` in the chart at `a`. -/
def ppart (a : X) (k : ℕ) (x : X) : ℂ := ((chartAt ℂ a x - chartAt ℂ a a) ^ (k + 1))⁻¹

lemma chart_sub_ne_zero {a x : X} (hx : x ∈ (chartAt ℂ a).source) (hxa : x ≠ a) :
    chartAt ℂ a x - chartAt ℂ a a ≠ 0 :=
  sub_ne_zero.2 fun h => hxa ((chartAt ℂ a).injOn hx (mem_chart_source ℂ a) h)

variable [IsManifold 𝓘(ℂ) 1 X]

lemma chartAt_mem_maximalAtlas (a : X) : chartAt ℂ a ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
  IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) a

lemma mdiffOn_ppart (a : X) (k : ℕ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ppart a k) ((chartAt ℂ a).source ∩ {a}ᶜ) := by
  set e := chartAt ℂ a with he_def
  rw [mdiffOn_iff_chart (chartAt_mem_maximalAtlas a) inter_subset_left]
  have hd : DifferentiableOn ℂ (fun w => ((w - e a) ^ (k + 1))⁻¹) (e '' ((chartAt ℂ a).source ∩ {a}ᶜ)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hne : e x - e a ≠ 0 := chart_sub_ne_zero hx.1 hx.2
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - e a) ^ (k + 1)) (e x) := by fun_prop
    exact (h1.inv (pow_ne_zero _ hne)).differentiableWithinAt
  refine hd.congr ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [Function.comp_apply, ppart, he_def, (chartAt ℂ a).left_inv hx.1]

/-- The two-set cover `{chart source at a, X \ {a}}`. -/
def cov2 (a : X) (b : Bool) : Set X := bif b then (chartAt ℂ a).source else {a}ᶜ

/-- The principal-part cocycles on `cov2 a`. -/
def pcoc (a : X) (k : ℕ) (s t : Bool) (x : X) : ℂ :=
  if s = t then 0 else if s then ppart a k x else -ppart a k x

lemma isCocycle_pcoc (a : X) (k : ℕ) : (holoSheafM X).IsCocycle (cov2 a) (pcoc a k) := by
  refine ⟨fun s t => ?_, fun s t u x _ => ?_⟩
  · cases s <;> cases t
    · exact mdifferentiableOn_const
    · change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => -ppart a k x) ({a}ᶜ ∩ (chartAt ℂ a).source)
      rw [inter_comm]; exact (mdiffOn_ppart a k).neg
    · exact (mdiffOn_ppart a k).mono subset_rfl
    · exact mdifferentiableOn_const
  · cases s <;> cases t <;> cases u <;> simp [pcoc]

lemma isOpen_cov2 [T2Space X] (a : X) (b : Bool) : IsOpen (cov2 a b) := by
  cases b
  · exact isOpen_compl_singleton
  · exact (chartAt ℂ a).open_source

lemma iUnion_cov2 (a : X) : ⋃ b, cov2 a b = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  by_cases hx : x = a
  · exact ⟨true, hx ▸ mem_chart_source ℂ a⟩
  · exact ⟨false, hx⟩

/-- The shortest coboundary combination of principal parts has nonzero top coefficient. -/
lemma exists_top_comb (a : X) (n : ℕ)
    (hQ : ∃ c : Fin (n + 1) → ℂ, c ≠ 0 ∧ (holoSheafM X).IsCobdry (cov2 a)
      fun s t x => ∑ k : Fin (n + 1), c k * pcoc a k s t x) :
    ∃ M ≤ n, ∃ c : Fin (M + 1) → ℂ, c (Fin.last M) ≠ 0 ∧ (holoSheafM X).IsCobdry (cov2 a)
      fun s t x => ∑ k : Fin (M + 1), c k * pcoc a k s t x := by
  classical
  let Q : ℕ → Prop := fun M => ∃ c : Fin M → ℂ, c ≠ 0 ∧ (holoSheafM X).IsCobdry (cov2 a)
    fun s t x => ∑ k : Fin M, c k * pcoc a k s t x
  have hex : ∃ M, Q M := ⟨n + 1, hQ⟩
  set M₀ := Nat.find hex with hM₀
  have hpos : M₀ ≠ 0 := by
    intro h0
    obtain ⟨c, hc, -⟩ := Nat.find_spec hex
    apply hc
    funext k
    exact (Fin.cast h0 k).elim0
  obtain ⟨M, hM⟩ : ∃ M, M₀ = M + 1 := Nat.exists_eq_succ_of_ne_zero hpos
  have hspec : Q (M + 1) := hM ▸ Nat.find_spec hex
  obtain ⟨c, hc, hcb⟩ := hspec
  have hc' : ∀ (c' : Fin (M + 1) → ℂ), c' ≠ 0 → (holoSheafM X).IsCobdry (cov2 a)
      (fun s t x => ∑ k : Fin (M + 1), c' k * pcoc a k s t x) → c' (Fin.last M) ≠ 0 := by
    intro c' hc'0 hcb' hlast
    have hmin : ¬ Q M := Nat.find_min hex (by omega)
    apply hmin
    refine ⟨fun k => c' k.castSucc, fun h => hc'0 ?_, ?_⟩
    · funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · exact hlast
      · exact congrFun h j
    · obtain ⟨g, hgP, hg⟩ := hcb'
      refine ⟨g, hgP, fun s t x hx => ?_⟩
      have := hg s t x hx
      simp only [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at this
      exact this
  have hle : M₀ ≤ n + 1 := Nat.find_min' hex hQ
  refine ⟨M, by omega, c, hc' c hc hcb, hcb⟩

/-- The numerator `∑_k c_k w^{M-k}` of a principal part `∑_{k ≤ M} c_k w^{-(k+1)}`. -/
def pnum {M : ℕ} (c : Fin (M + 1) → ℂ) (w : ℂ) : ℂ := ∑ k : Fin (M + 1), c k * w ^ (M + 1 - (k.val + 1))

lemma continuous_pnum {M : ℕ} (c : Fin (M + 1) → ℂ) : Continuous (pnum c) := by
  unfold pnum; fun_prop

lemma pnum_zero {M : ℕ} (c : Fin (M + 1) → ℂ) : pnum c 0 = c (Fin.last M) := by
  rw [pnum, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
  rw [Finset.sum_eq_zero, zero_add]
  intro k _
  rw [zero_pow (by omega), mul_zero]

lemma sum_ppow_eq {M : ℕ} (c : Fin (M + 1) → ℂ) {w : ℂ} (hw : w ≠ 0) :
    ∑ k : Fin (M + 1), c k * (w ^ (k.val + 1))⁻¹ = pnum c w * (w ^ (M + 1))⁻¹ := by
  rw [pnum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.val + 1 ≤ M + 1 := k.2
  rw [pow_sub₀ w hw hk]
  field_simp

variable [T2Space X]

/-- **A meromorphic function with a single prescribed pole (Forster 14.12)** on a compact Riemann
surface, with a uniform bound on the pole order. -/
theorem exists_meromorphic_pole [CompactSpace X] :
    ∃ n : ℕ, ∀ a : X, ∃ F : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F {a}ᶜ ∧
      Tendsto (fun x => ‖F x‖) (𝓝[≠] a) atTop ∧
      ∃ M ≤ n, ∃ (c : Fin (M + 1) → ℂ) (G : X → ℂ), c (Fin.last M) ≠ 0 ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (chartAt ℂ a).source ∧
        ∀ x ∈ (chartAt ℂ a).source, x ≠ a →
          F x = G x + ∑ k : Fin (M + 1), c k * ((chartAt ℂ a x - chartAt ℂ a a) ^ (k.val + 1))⁻¹ := by
  obtain ⟨n, hn⟩ := h1_dim_bound X
  refine ⟨n, fun a => ?_⟩
  obtain ⟨c₀, hc₀, hcb₀⟩ := hn Bool (cov2 a) (isOpen_cov2 a) (iUnion_cov2 a) (n + 1) (by omega)
    (fun k => pcoc a k) fun k => isCocycle_pcoc a k
  obtain ⟨M, hMn, c, hc, G, hGP, hG⟩ := exists_top_comb a n ⟨c₀, hc₀, hcb₀⟩
  set e := chartAt ℂ a with he_def
  have hGt : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G true) e.source := hGP true
  have hGf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G false) {a}ᶜ := hGP false
  have hrel : ∀ x ∈ e.source, x ≠ a →
      G false x = G true x + ∑ k : Fin (M + 1), c k * ((e x - e a) ^ (k.val + 1))⁻¹ := by
    intro x hx hxa
    have h := hG true false x ⟨hx, hxa⟩
    simp only [pcoc, Bool.true_eq_false, ite_false, ite_true, ppart] at h
    rw [← he_def] at h
    linear_combination -h
  refine ⟨G false, hGf, ?_, M, hMn, c, G true, hc, hGt, hrel⟩
  -- the pole
  have hsrc : ∀ᶠ x in 𝓝[≠] a, x ∈ e.source :=
    nhdsWithin_le_nhds (e.open_source.mem_nhds (mem_chart_source ℂ a))
  have hne : ∀ᶠ x in 𝓝[≠] a, x ≠ a := self_mem_nhdsWithin
  have hw : Tendsto (fun x => e x - e a) (𝓝[≠] a) (𝓝 0) := by
    have h : ContinuousAt (fun x => e x - e a) a :=
      (e.continuousAt (mem_chart_source ℂ a)).sub continuousAt_const
    have := h.tendsto
    simp only [sub_self] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hq : Tendsto (fun x => ‖pnum c (e x - e a)‖) (𝓝[≠] a) (𝓝 ‖c (Fin.last M)‖) := by
    have := ((continuous_pnum c).tendsto 0).comp hw
    rw [pnum_zero] at this
    exact this.norm
  have hpow : Tendsto (fun x => ‖(e x - e a) ^ (M + 1)‖) (𝓝[≠] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hw.pow (M + 1)).norm
      simpa using this
    · filter_upwards [hsrc, hne] with x hx hxa
      exact norm_pos_iff.2 (pow_ne_zero _ (chart_sub_ne_zero hx hxa))
  have hinv : Tendsto (fun x => ‖(e x - e a) ^ (M + 1)‖⁻¹) (𝓝[≠] a) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow
  have hP : Tendsto (fun x => ‖pnum c (e x - e a)‖ * ‖(e x - e a) ^ (M + 1)‖⁻¹) (𝓝[≠] a) atTop :=
    Tendsto.pos_mul_atTop (norm_pos_iff.2 hc) hq hinv
  have hGc : Tendsto (fun x => ‖G true x‖) (𝓝[≠] a) (𝓝 ‖G true a‖) := by
    have hca : ContinuousAt (G true) a :=
      ((hGt a (mem_chart_source ℂ a)).mdifferentiableAt
        (e.open_source.mem_nhds (mem_chart_source ℂ a))).continuousAt
    exact tendsto_nhdsWithin_of_tendsto_nhds hca.tendsto.norm
  have hsum : Tendsto (fun x => ‖pnum c (e x - e a)‖ * ‖(e x - e a) ^ (M + 1)‖⁻¹ + -‖G true x‖)
      (𝓝[≠] a) atTop := hP.atTop_add hGc.neg
  refine tendsto_atTop_mono' _ ?_ hsum
  filter_upwards [hsrc, hne] with x hx hxa
  have hw0 := chart_sub_ne_zero hx hxa
  rw [hrel x hx hxa, sum_ppow_eq c hw0]
  have h1 : ‖pnum c (e x - e a)‖ * ‖(e x - e a) ^ (M + 1)‖⁻¹ =
      ‖pnum c (e x - e a) * ((e x - e a) ^ (M + 1))⁻¹‖ := by
    rw [norm_mul, norm_inv]
  rw [h1]
  have h2 := norm_sub_le (G true x + pnum c (e x - e a) * ((e x - e a) ^ (M + 1))⁻¹) (G true x)
  rw [add_sub_cancel_left] at h2
  linarith

end Artin

end StableAdams.EtaleHomotopyType
