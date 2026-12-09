module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.CompactlySupportedSmooth
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.Wirtinger.Calculus
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.LocalComplexHessian
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# The Morrey–Kohn–Hörmander identity on `X`

For a weight `φ` smooth on `Ω`, pulled back to `X`:

* `ipX q φ a b = ∫ p_*(a b̄ e^{-φ∘q})`, the weighted pairing on `X`;
* `deltaX hq φ j w = ∂ⱼ w - ∂ⱼφ · w`;
* `thetaX hq φ f = -∑ⱼ deltaX φ j fⱼ`.

**`mkh_identity_X`**: for a compactly supported smooth `(0,1)`-form `f` on `X`, with `⟨a, b⟩` the
pairing `ipX q φ a b` and `φ_{jk̄} = hessC φ j k` the complex Hessian of `φ`,

  `⟨ϑf, ϑf⟩ + ½ ∑_{j,k} ⟨∂̄ⱼfₖ - ∂̄ₖfⱼ, ∂̄ⱼfₖ - ∂̄ₖfⱼ⟩`
  `  = ∑_{j,k} ∫ p_*(φ_{jk̄} fⱼ f̄ₖ e^{-φ∘q}) + ∑_{j,k} ⟨∂̄ₖfⱼ, ∂̄ₖfⱼ⟩`,

where `ϑf = thetaX hq φ f`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  (hsurj : Surjective q)

/-- The weighted pairing on `X`. -/
def ipX (q : X → Ω) (φ : (Fin n → ℂ) → ℝ) (a b : X → ℂ) : ℂ :=
  ∫ z, pushF q (fun x => a x * conj (b x) * wt φ (q x)) z

/-- The twisted derivative `∂ⱼ w - ∂ⱼφ w` on `X`. -/
def deltaX (φ : (Fin n → ℂ) → ℝ) (j : Fin n) (w : X → ℂ) (x : X) : ℂ :=
  dzX hq j w x - dzJ j (phC φ) (q x) * w x

/-- The formal adjoint of `∂̄` on `X`. -/
def thetaX (φ : (Fin n → ℂ) → ℝ) (f : Fin n → X → ℂ) (x : X) : ℂ := -∑ j, deltaX hq φ j (f j) x

variable {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω)

include hΩ hφ in
lemma smoothX_dzJ_phC (j : Fin n) : SmoothX hq fun x => dzJ j (phC φ) (q x) :=
  smoothX_pullback hΩ hq (contDiffOn_dzJ' hΩ (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ) j)

include hΩ hφ in
lemma smoothX_hessC (j k : Fin n) : SmoothX hq fun x => hessC φ j k (q x) :=
  smoothX_pullback hΩ hq (contDiffOn_dbarJ hΩ
    (contDiffOn_dzJ' hΩ (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ) j) k)

include hΩ hφ in
lemma SmoothX.deltaX {w : X → ℂ} (hw : SmoothX hq w) (j : Fin n) :
    SmoothX hq (deltaX hq φ j w) :=
  (hw.dzX hΩ hq j).sub hq ((smoothX_dzJ_phC hΩ hq hφ j).mul' hq hw)

include hΩ hφ in
lemma NiceX.deltaX {w : X → ℂ} (hw : NiceX hq w) (j : Fin n) : NiceX hq (deltaX hq φ j w) :=
  ⟨hw.1.deltaX hΩ hq hφ j, by
    refine hw.2.mono' fun x hx => by_contra fun h => hx ?_
    show opX hq (dzJ j) w x - dzJ j (phC φ) (q x) * w x = 0
    rw [image_eq_zero_of_notMem_tsupport h, mul_zero, sub_zero]
    exact opX_eq_zero_of_notMem hΩ hq (isLocalOp_dzJ j) (fun z => by simp [dzJ]) h⟩

include hΩ hφ in
/-- `δⱼ w · e^{-φ} = ∂ⱼ(w e^{-φ})` on `X`. -/
lemma deltaX_mul_wt {w : X → ℂ} (hw : SmoothX hq w) (j : Fin n) (x : X) :
    deltaX hq φ j w x * wt φ (q x) = dzX hq j (fun y => w y * wt φ (q y)) x := by
  rw [dzX_mul hΩ hq hw (smoothX_wt hΩ hq hφ) j x]
  have h1 : dzX hq j (fun y => wt φ (q y)) x = dzJ j (wt φ) (q x) :=
    dzJ_congr j (lift_pullback hΩ hq (wt φ) x)
  have hφd : DifferentiableAt ℝ φ (q x) :=
    (hφ.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (q x).2)
  rw [h1, dzJ_wt' hφd j, deltaX]
  ring

lemma dzX_conj {v : X → ℂ} (hv : SmoothX hq v) (j : Fin n) (x : X) :
    dzX hq j (fun y => conj (v y)) x = conj (dbarX hq j v x) :=
  dzJ_conj j ((hv x).differentiableAt (by simp))

include hfin in
lemma pushF_conj (F : X → ℂ) (z : Fin n → ℂ) :
    conj (pushF q F z) = pushF q (fun x => conj (F x)) z := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z), map_sum]

include hΩ hfin hsurj hφ in
lemma integrable_ipX_left {a b : X → ℂ} (ha : NiceX hq a) (hb : SmoothX hq b) :
    Integrable (pushF q fun x => a x * conj (b x) * wt φ (q x)) :=
  integrable_pushF hΩ hq hfin hsurj
    (NiceX.mul_right hq (NiceX.mul_right hq ha (hb.conj hq)) (smoothX_wt hΩ hq hφ))

include hΩ hfin hsurj hφ in
lemma integrable_ipX_right {a b : X → ℂ} (ha : SmoothX hq a) (hb : NiceX hq b) :
    Integrable (pushF q fun x => a x * conj (b x) * wt φ (q x)) :=
  integrable_pushF hΩ hq hfin hsurj
    (NiceX.mul_right hq (NiceX.mul_left hq ha hb.conj) (smoothX_wt hΩ hq hφ))

include hfin in
lemma pushF_sub (F G : X → ℂ) (z : Fin n → ℂ) :
    pushF q (fun x => F x - G x) z = pushF q F z - pushF q G z :=
  finsum_mem_sub_distrib F G (finite_fib hfin z)

include hfin in
lemma pushF_neg (F : X → ℂ) (z : Fin n → ℂ) :
    pushF q (fun x => -F x) z = -pushF q F z := by
  simp only [pushF]; rw [finsum_mem_neg_distrib _ (finite_fib hfin z)]

section ip

include hfin in
lemma ipX_conj (a b : X → ℂ) : conj (ipX q φ a b) = ipX q φ b a := by
  simp only [ipX]
  rw [← integral_conj]
  congr 1; funext z
  rw [pushF_conj hfin]
  congr 1; funext x
  simp only [map_mul, Complex.conj_conj, wt, Complex.conj_ofReal]
  ring

include hΩ hfin hsurj hφ in
lemma ipX_sub_left {a b c : X → ℂ} (ha : NiceX hq a) (hb : NiceX hq b) (hc : SmoothX hq c) :
    ipX q φ (fun x => a x - b x) c = ipX q φ a c - ipX q φ b c := by
  simp only [ipX]
  rw [← integral_sub (integrable_ipX_left hΩ hq hfin hsurj hφ ha hc)
    (integrable_ipX_left hΩ hq hfin hsurj hφ hb hc)]
  congr 1; funext z
  rw [← pushF_sub hfin]
  congr 1; funext x; ring

include hΩ hfin hsurj hφ in
lemma ipX_sub_right {a b c : X → ℂ} (ha : NiceX hq a) (hb : SmoothX hq b) (hc : SmoothX hq c) :
    ipX q φ a (fun x => b x - c x) = ipX q φ a b - ipX q φ a c := by
  simp only [ipX]
  rw [← integral_sub (integrable_ipX_left hΩ hq hfin hsurj hφ ha hb)
    (integrable_ipX_left hΩ hq hfin hsurj hφ ha hc)]
  congr 1; funext z
  rw [← pushF_sub hfin]
  congr 1; funext x; simp only [map_sub]; ring

include hfin in
lemma ipX_neg_left {a b : X → ℂ} : ipX q φ (fun x => -a x) b = -ipX q φ a b := by
  simp only [ipX]; rw [← integral_neg]; congr 1; funext z
  rw [← pushF_neg hfin]; congr 1; funext x; ring

include hfin in
lemma ipX_neg_right {a b : X → ℂ} : ipX q φ a (fun x => -b x) = -ipX q φ a b := by
  simp only [ipX]; rw [← integral_neg]; congr 1; funext z
  rw [← pushF_neg hfin]; congr 1; funext x; simp only [map_neg]; ring

include hΩ hfin hsurj hφ in
lemma ipX_sum_left {ι : Type*} (s : Finset ι) {A : ι → X → ℂ} {b : X → ℂ}
    (hA : ∀ i, NiceX hq (A i)) (hb : SmoothX hq b) :
    ipX q φ (fun x => ∑ i ∈ s, A i x) b = ∑ i ∈ s, ipX q φ (A i) b := by
  simp only [ipX]
  rw [← integral_finsetSum _ fun i _ => integrable_ipX_left hΩ hq hfin hsurj hφ (hA i) hb]
  congr 1; funext z
  rw [← pushF_sum hfin]
  congr 1; funext x; rw [Finset.sum_mul, Finset.sum_mul]

include hΩ hfin hsurj hφ in
lemma ipX_sum_right {ι : Type*} (s : Finset ι) {a : X → ℂ} {B : ι → X → ℂ}
    (ha : SmoothX hq a) (hB : ∀ i, NiceX hq (B i)) :
    ipX q φ a (fun x => ∑ i ∈ s, B i x) = ∑ i ∈ s, ipX q φ a (B i) := by
  simp only [ipX]
  rw [← integral_finsetSum _ fun i _ => integrable_ipX_right hΩ hq hfin hsurj hφ ha (hB i)]
  congr 1; funext z
  rw [← pushF_sum hfin]
  congr 1; funext x; rw [map_sum, Finset.mul_sum, Finset.sum_mul]

end ip

include hΩ hfin hsurj hφ in
/-- **Weighted integration by parts on `X`.** -/
theorem ipX_deltaX {w v : X → ℂ} (hw : SmoothX hq w) (hv : SmoothX hq v)
    (hc : HasCompactSupport w ∨ HasCompactSupport v) (j : Fin n) :
    ipX q φ (deltaX hq φ j w) v = -ipX q φ w (dbarX hq j v) := by
  have hc' : HasCompactSupport (fun y => w y * wt φ (q y)) ∨
      HasCompactSupport (fun y => conj (v y)) :=
    hc.imp (fun h => h.mul_right) (fun h => h.comp_left (map_zero (starRingEnd ℂ)))
  have key := integral_pushF_mul_dzX hΩ hq hfin hsurj (F := fun y => w y * wt φ (q y))
    (G := fun y => conj (v y)) (hw.mul' hq (smoothX_wt hΩ hq hφ)) (hv.conj hq) hc' j
  simp only [ipX]
  have e1 : (fun x => deltaX hq φ j w x * conj (v x) * wt φ (q x)) =
      fun x => dzX hq j (fun y => w y * wt φ (q y)) x * conj (v x) := by
    funext x; rw [← deltaX_mul_wt hΩ hq hφ hw j x]; ring
  have e2 : (fun x => w x * conj (dbarX hq j v x) * wt φ (q x)) =
      fun x => (w x * wt φ (q x)) * dzX hq j (fun y => conj (v y)) x := by
    funext x; rw [dzX_conj hq hv j x]; ring
  rw [e1, e2, key, neg_neg]

include hΩ hφ in
/-- **The commutator `[∂̄_k, δ_j] = -φ_{jk̄}` on `X`.** -/
theorem dbarX_deltaX {w : X → ℂ} (hw : SmoothX hq w) (j k : Fin n) (x : X) :
    dbarX hq k (deltaX hq φ j w) x =
      deltaX hq φ j (dbarX hq k w) x - hessC φ j k (q x) * w x := by
  have hlift : lift hq (deltaX hq φ j w) x =ᶠ[𝓝 (q x : Fin n → ℂ)]
      deltaJ φ j (lift hq w x) := by
    filter_upwards [lift_dzX hΩ hq j w x, q_sec_eventually hΩ hq x] with z h1 h2
    change dzX hq j w (sec hq x z) - dzJ j (phC φ) (q (sec hq x z)) * w (sec hq x z) =
      dzJ j (lift hq w x) z - dzJ j (phC φ) z * lift hq w x z
    rw [h2]
    exact congrArg (· - dzJ j (phC φ) z * lift hq w x z) h1
  obtain ⟨V, hVo, hxV, hV⟩ := hw.exists_contDiffOn hΩ hq x
  have hz : (q x : Fin n → ℂ) ∈ V ∩ Ω := ⟨hxV, (q x).2⟩
  have h1 : dbarX hq k (deltaX hq φ j w) x = SCV.dbarJ k (deltaJ φ j (lift hq w x)) (q x) :=
    dbarJ_congr k hlift
  rw [h1, dbarJ_deltaJ_at (hVo.inter hΩ) hz (hφ.mono inter_subset_right)
    (hV.mono inter_subset_left) j k]
  have h2 : dzX hq j (dbarX hq k w) x = dzJ j (SCV.dbarJ k (lift hq w x)) (q x) :=
    dzJ_congr j (lift_dbarX hΩ hq k w x)
  have h3 : lift hq w x (q x) = w x := by simp only [lift, sec_self]
  simp only [deltaX, deltaJ, h2, h3]
  rfl

include hΩ hφ in
lemma conj_hessX (j k : Fin n) (x : X) :
    conj (hessC φ j k (q x)) = hessC φ k j (q x) :=
  conj_hessC_at hΩ (q x).2 hφ j k

include hΩ hfin hsurj hφ in
/-- The pairing of two twisted derivatives on `X`. -/
lemma ipX_deltaX_deltaX {f : Fin n → X → ℂ} (hf : ∀ j, NiceX hq (f j)) (j k : Fin n) :
    ipX q φ (deltaX hq φ j (f j)) (deltaX hq φ k (f k)) =
      ipX q φ (dbarX hq k (f j)) (dbarX hq j (f k)) +
        ∫ z, pushF q (fun x => hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z := by
  have hDk := (hf k).deltaX hΩ hq hφ k
  rw [ipX_deltaX hΩ hq hfin hsurj hφ (hf j).1 hDk.1 (Or.inl (hf j).2) j]
  have hb : dbarX hq j (deltaX hq φ k (f k)) =
      fun x => deltaX hq φ k (dbarX hq j (f k)) x - hessC φ k j (q x) * f k x :=
    funext fun x => dbarX_deltaX hΩ hq hφ (hf k).1 k j x
  rw [hb]
  have hG := (hf k).dbarX hΩ hq j
  rw [ipX_sub_right hΩ hq hfin hsurj hφ (hf j) (hG.deltaX hΩ hq hφ k).1
    ((smoothX_hessC hΩ hq hφ k j).mul' hq (hf k).1)]
  have hd : ipX q φ (f j) (deltaX hq φ k (dbarX hq j (f k))) =
      -ipX q φ (dbarX hq k (f j)) (dbarX hq j (f k)) := by
    rw [← ipX_conj hfin, ipX_deltaX hΩ hq hfin hsurj hφ hG.1 (hf j).1 (Or.inl hG.2) k, map_neg,
      ipX_conj hfin]
  have he : ipX q φ (f j) (fun x => hessC φ k j (q x) * f k x) =
      ∫ z, pushF q (fun x => hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z := by
    simp only [ipX]
    congr 1; funext z; congr 1; funext x
    rw [map_mul, conj_hessX (q := q) hΩ hφ k j x]; ring
  rw [hd, he]
  ring

include hΩ hfin hsurj hφ in
/-- **The Morrey–Kohn–Hörmander identity on `X`.** -/
theorem mkh_identity_X {f : Fin n → X → ℂ} (hf : ∀ j, NiceX hq (f j)) :
    ipX q φ (thetaX hq φ f) (thetaX hq φ f) + (1 / 2 : ℂ) * ∑ j, ∑ k,
      ipX q φ (fun x => dbarX hq j (f k) x - dbarX hq k (f j) x)
        (fun x => dbarX hq j (f k) x - dbarX hq k (f j) x) =
    ∑ j, ∑ k,
        (∫ z, pushF q (fun x => hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z) +
      ∑ j, ∑ k, ipX q φ (dbarX hq k (f j)) (dbarX hq k (f j)) := by
  have hD : ∀ j, NiceX hq (deltaX hq φ j (f j)) := fun j => (hf j).deltaX hΩ hq hφ j
  have hS : NiceX hq fun x => ∑ j, deltaX hq φ j (f j) x := NiceX.sum hq _ hD
  have ha : ∀ j k, NiceX hq (dbarX hq j (f k)) := fun j k => (hf k).dbarX hΩ hq j
  have h1 : ipX q φ (thetaX hq φ f) (thetaX hq φ f) = ∑ j, ∑ k,
      (ipX q φ (dbarX hq k (f j)) (dbarX hq j (f k)) +
        ∫ z, pushF q (fun x => hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z) := by
    have : thetaX hq φ f = fun x => -∑ j, deltaX hq φ j (f j) x := rfl
    rw [this, ipX_neg_left hfin, ipX_neg_right hfin, neg_neg,
      ipX_sum_left hΩ hq hfin hsurj hφ _ hD hS.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ipX_sum_right hΩ hq hfin hsurj hφ _ (hD j).1 hD]
    exact Finset.sum_congr rfl fun k _ => ipX_deltaX_deltaX hΩ hq hfin hsurj hφ hf j k
  have h2 : ∀ j k, ipX q φ (fun x => dbarX hq j (f k) x - dbarX hq k (f j) x)
      (fun x => dbarX hq j (f k) x - dbarX hq k (f j) x) =
      ipX q φ (dbarX hq j (f k)) (dbarX hq j (f k)) -
        ipX q φ (dbarX hq j (f k)) (dbarX hq k (f j)) -
        (ipX q φ (dbarX hq k (f j)) (dbarX hq j (f k)) -
          ipX q φ (dbarX hq k (f j)) (dbarX hq k (f j))) := by
    intro j k
    have hc : SmoothX hq fun x => dbarX hq j (f k) x - dbarX hq k (f j) x :=
      (ha j k).1.sub hq (ha k j).1
    rw [ipX_sub_left hΩ hq hfin hsurj hφ (ha j k) (ha k j) hc,
      ipX_sub_right hΩ hq hfin hsurj hφ (ha j k) (ha j k).1 (ha k j).1,
      ipX_sub_right hΩ hq hfin hsurj hφ (ha k j) (ha j k).1 (ha k j).1]
  simp_rw [h2, Finset.sum_sub_distrib]
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  set P := ∑ j, ∑ k, ipX q φ (dbarX hq j (f k)) (dbarX hq j (f k))
  set Q := ∑ j, ∑ k, ipX q φ (dbarX hq j (f k)) (dbarX hq k (f j))
  have hP : ∑ j, ∑ k, ipX q φ (dbarX hq k (f j)) (dbarX hq k (f j)) = P := Finset.sum_comm
  have hQ : ∑ j, ∑ k, ipX q φ (dbarX hq k (f j)) (dbarX hq j (f k)) = Q := Finset.sum_comm
  rw [hP, hQ]
  ring

end RDom

end StableAdams.EtaleHomotopyType
