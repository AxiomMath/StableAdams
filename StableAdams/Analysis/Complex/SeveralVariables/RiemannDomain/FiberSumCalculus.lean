module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSum
public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Calculus
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TopologicalSupport
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedWeight
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.Wirtinger.Calculus

@[expose] public section

/-!
# Fibre sums, derivatives and integration by parts on `X`

* `contDiffAt_pushF`, `dbarJ_pushF`, `dzJ_pushF`: fibre sums of smooth functions are smooth on `Ω`
  and commute with `∂̄ⱼ` and `∂ⱼ`.
* `isTestOn_pushF`: the fibre sum of a compactly supported smooth function is a test function on `Ω`.
* `dbarX_mul`, `dzX_mul`: Leibniz rules on `X`.
* **`integral_pushF_mul_dbarX`**: integration by parts on `X`,
  `∫ p_*(F ∂̄ⱼG) = -∫ p_*(∂̄ⱼF G)`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

lemma contDiffOn_dzJ' {F : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (j : Fin n) : ContDiffOn ℝ ∞ (dzJ j F) V := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F) V := hF.fderiv_of_isOpen hV (by simp)
  have e : dzJ j F = fun w => (1 / 2 : ℂ) * (fderiv ℝ F w (Pi.single j 1) -
      Complex.I * fderiv ℝ F w (Pi.single j Complex.I)) := funext fun w => dzJ_apply' F w j
  rw [e]
  have h1 : ∀ v : Fin n → ℂ, ContDiffOn ℝ ∞ (fun w => fderiv ℝ F w v) V := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn hd
  exact contDiffOn_const.mul ((h1 _).sub (contDiffOn_const.mul (h1 _)))

lemma dbarJ_finset_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (j : Fin n) (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    SCV.dbarJ j (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, SCV.dbarJ j (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact dbarJ_of_eventually_zero j (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [dbarJ_add j (hF a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

lemma dzJ_finset_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (j : Fin n) (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dzJ j (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, dzJ j (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dzJ]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [dzJ_add' j (hF a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

variable {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)

include hΩ hfin in
lemma contDiffAt_pushF {F : X → ℂ} (hF : SmoothX hq F) (x₀ : X) :
    ContDiffAt ℝ ∞ (pushF q F) (q x₀ : Fin n → ℂ) := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (pushF_local hΩ hq hfin F x₀)
  refine ContDiffAt.sum fun x hx => ?_
  have hx' : q x = q x₀ := (hfin (q x₀)).mem_toFinset.1 hx
  have := hF x
  rwa [hx'] at this

include hΩ hfin in
lemma dbarJ_pushF {F : X → ℂ} (hF : SmoothX hq F) (j : Fin n) (x₀ : X) :
    SCV.dbarJ j (pushF q F) (q x₀ : Fin n → ℂ) = pushF q (dbarX hq j F) (q x₀ : Fin n → ℂ) := by
  rw [dbarJ_congr j (pushF_local hΩ hq hfin F x₀), pushF_self hΩ hq hfin]
  rw [dbarJ_finset_sum _ j fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : q x = q x₀ := (hfin (q x₀)).mem_toFinset.1 hx
    change _ = SCV.dbarJ j (lift hq F x) (q x : Fin n → ℂ)
    rw [hx']; rfl
  · have hx' : q x = q x₀ := (hfin (q x₀)).mem_toFinset.1 hx
    have := (hF x).differentiableAt (by simp)
    rw [hx'] at this
    exact this

include hΩ hfin in
lemma dzJ_pushF {F : X → ℂ} (hF : SmoothX hq F) (j : Fin n) (x₀ : X) :
    dzJ j (pushF q F) (q x₀ : Fin n → ℂ) = pushF q (dzX hq j F) (q x₀ : Fin n → ℂ) := by
  rw [dzJ_congr j (pushF_local hΩ hq hfin F x₀), pushF_self hΩ hq hfin]
  rw [dzJ_finset_sum _ j fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : q x = q x₀ := (hfin (q x₀)).mem_toFinset.1 hx
    change _ = dzJ j (lift hq F x) (q x : Fin n → ℂ)
    rw [hx']; rfl
  · have hx' : q x = q x₀ := (hfin (q x₀)).mem_toFinset.1 hx
    have := (hF x).differentiableAt (by simp)
    rw [hx'] at this
    exact this

/-- The image of a support in `Ω`. -/
def supImg (q : X → Ω) (F : X → ℂ) : Set (Fin n → ℂ) :=
  (fun x => (q x : Fin n → ℂ)) '' tsupport F

include hq in
lemma isCompact_supImg {F : X → ℂ} (hc : HasCompactSupport F) : IsCompact (supImg q F) :=
  hc.image (continuous_subtype_val.comp hq.continuous)

omit [TopologicalSpace X] in
lemma supImg_subset (F : X → ℂ) [TopologicalSpace X] : supImg q F ⊆ Ω := by
  rintro _ ⟨x, -, rfl⟩; exact (q x).2

omit [TopologicalSpace X] in
lemma pushF_eq_zero_of_notMem [TopologicalSpace X] {F : X → ℂ} {z : Fin n → ℂ}
    (hz : z ∉ supImg q F) : pushF q F z = 0 :=
  pushF_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport fun h => hz ⟨x, h, hx⟩

include hΩ hfin in
/-- **Fibre sums of compactly supported smooth functions are test functions.** -/
lemma isTestOn_pushF (hsurj : Surjective q) {F : X → ℂ} (hF : SmoothX hq F)
    (hc : HasCompactSupport F) : IsTestOn Ω (pushF q F) := by
  have hK := isCompact_supImg hq hc
  have hv : ∀ z ∉ supImg q F, pushF q F z = 0 := fun z hz => pushF_eq_zero_of_notMem hz
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun z => ?_, HasCompactSupport.intro hK hv⟩,
    (tsupport_subset_of_vanish hK.isClosed hv).trans (supImg_subset F)⟩
  by_cases hz : z ∈ Ω
  · obtain ⟨x₀, hx₀⟩ := hsurj ⟨z, hz⟩
    have := contDiffAt_pushF hΩ hq hfin hF x₀
    rwa [hx₀] at this
  · have hzK : z ∉ supImg q F := fun h => hz (supImg_subset F h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact hv y hy

include hΩ in
lemma dbarX_mul {F G : X → ℂ} (hF : SmoothX hq F) (hG : SmoothX hq G) (j : Fin n) (x : X) :
    dbarX hq j (fun y => F y * G y) x = dbarX hq j F x * G x + F x * dbarX hq j G x := by
  have h := dbarJ_mul j ((hF x).differentiableAt (by simp)) ((hG x).differentiableAt (by simp))
  change SCV.dbarJ j (fun z => lift hq F x z * lift hq G x z) _ = _
  rw [h]
  simp only [dbarX, opX, lift, sec_self]

include hΩ in
lemma dzX_mul {F G : X → ℂ} (hF : SmoothX hq F) (hG : SmoothX hq G) (j : Fin n) (x : X) :
    dzX hq j (fun y => F y * G y) x = dzX hq j F x * G x + F x * dzX hq j G x := by
  have h := dzJ_mul j ((hF x).differentiableAt (by simp)) ((hG x).differentiableAt (by simp))
  change dzJ j (fun z => lift hq F x z * lift hq G x z) _ = _
  rw [h]
  simp only [dzX, opX, lift, sec_self]

include hΩ in
lemma SmoothX.dbarX {F : X → ℂ} (hF : SmoothX hq F) (j : Fin n) : SmoothX hq (dbarX hq j F) :=
  hF.opX hΩ hq (isLocalOp_dbarJ j) fun _ _ hV hG => contDiffOn_dbarJ hV hG j

include hΩ in
lemma SmoothX.dzX {F : X → ℂ} (hF : SmoothX hq F) (j : Fin n) : SmoothX hq (dzX hq j F) :=
  hF.opX hΩ hq (isLocalOp_dzJ j) fun _ _ hV hG => contDiffOn_dzJ' hV hG j

include hΩ in
lemma opX_eq_zero_of_notMem {D : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ} (hD : IsLocalOp D)
    (hD0 : ∀ z, D (fun _ => 0) z = 0) {F : X → ℂ} {x : X} (hx : x ∉ tsupport F) :
    opX hq D F x = 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, F y = 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have h2 : lift hq F x =ᶠ[𝓝 (q x : Fin n → ℂ)] fun _ => 0 :=
    (tendsto_sec hΩ hq x).eventually h1
  rw [opX, hD _ _ _ h2, hD0]

lemma tsupport_subset_of_vanish' {Y E : Type*} [TopologicalSpace Y] [Zero E] {F : Y → E}
    {K : Set Y} (hK : IsClosed K) (h : ∀ y ∉ K, F y = 0) : tsupport F ⊆ K :=
  closure_minimal (fun y hy => by_contra fun hyK => hy (h y hyK)) hK

include hΩ in
lemma tsupport_dbarX_subset (F : X → ℂ) (j : Fin n) : tsupport (dbarX hq j F) ⊆ tsupport F :=
  tsupport_subset_of_vanish' (isClosed_tsupport F) fun x hx =>
    opX_eq_zero_of_notMem hΩ hq (isLocalOp_dbarJ j)
      (fun z => dbarJ_of_eventually_zero j (Eventually.of_forall fun _ => rfl)) hx

include hΩ in
lemma tsupport_dzX_subset (F : X → ℂ) (j : Fin n) : tsupport (dzX hq j F) ⊆ tsupport F :=
  tsupport_subset_of_vanish' (isClosed_tsupport F) fun x hx =>
    opX_eq_zero_of_notMem hΩ hq (isLocalOp_dzJ j) (fun z => by simp [dzJ]) hx

include hΩ hfin in
/-- `p_* ∂̄ⱼH = ∂̄ⱼ p_* H` for compactly supported smooth `H`. -/
lemma pushF_dbarX (hsurj : Surjective q) {H : X → ℂ} (hH : SmoothX hq H)
    (hc : HasCompactSupport H) (j : Fin n) (z : Fin n → ℂ) :
    pushF q (dbarX hq j H) z = SCV.dbarJ j (pushF q H) z := by
  by_cases hz : z ∈ Ω
  · obtain ⟨x₀, hx₀⟩ := hsurj ⟨z, hz⟩
    have := (dbarJ_pushF hΩ hq hfin hH j x₀).symm
    rwa [hx₀] at this
  · have h1 : pushF q (dbarX hq j H) z = 0 :=
      pushF_eq_zero fun x hx => absurd (hx ▸ (q x).2) hz
    have h2 : z ∉ tsupport (pushF q H) := fun h =>
      hz ((isTestOn_pushF hΩ hq hfin hsurj hH hc).2 h)
    rw [h1, dbarJ_of_notMem_tsupport j h2]

lemma integral_dbarJ_test {G : (Fin n → ℂ) → ℂ} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (j : Fin n) : ∫ z, SCV.dbarJ j G z = 0 := by
  have h := integral_mul_dbarJ (F := fun _ => (1 : ℂ)) contDiff_const (hG.of_le (by simp))
    (Or.inr hc) j
  have h0 : ∀ z, SCV.dbarJ j (fun _ => (1 : ℂ)) z = 0 := fun z => by
    rw [SCV.dbarJ, Artin.dbar]; simp
  simp only [one_mul, h0, zero_mul, integral_zero, neg_zero] at h
  exact h

include hΩ hfin in
/-- **Integration by parts on `X`.** -/
theorem integral_pushF_mul_dbarX (hsurj : Surjective q) {F G : X → ℂ} (hF : SmoothX hq F)
    (hG : SmoothX hq G) (hc : HasCompactSupport F ∨ HasCompactSupport G) (j : Fin n) :
    ∫ z, pushF q (fun x => F x * dbarX hq j G x) z =
      -∫ z, pushF q (fun x => dbarX hq j F x * G x) z := by
  have hcH : HasCompactSupport fun x => F x * G x := by
    rcases hc with h | h
    · exact h.mul_right
    · exact h.mul_left
  have hH : SmoothX hq fun x => F x * G x := hF.mul hq hG
  have hc1 : HasCompactSupport fun x => F x * dbarX hq j G x := by
    rcases hc with h | h
    · exact h.mul_right
    · exact HasCompactSupport.mul_left (h.mono' ((subset_tsupport _).trans (tsupport_dbarX_subset hΩ hq G j)))
  have hc2 : HasCompactSupport fun x => dbarX hq j F x * G x := by
    rcases hc with h | h
    · exact HasCompactSupport.mul_right (h.mono' ((subset_tsupport _).trans (tsupport_dbarX_subset hΩ hq F j)))
    · exact h.mul_left
  have hi1 : IsTest (pushF q fun x => F x * dbarX hq j G x) :=
    (isTestOn_pushF hΩ hq hfin hsurj (hF.mul hq (hG.dbarX hΩ hq j)) hc1).1
  have hi2 : IsTest (pushF q fun x => dbarX hq j F x * G x) :=
    (isTestOn_pushF hΩ hq hfin hsurj ((hF.dbarX hΩ hq j).mul hq hG) hc2).1
  have hsum : ∀ z, pushF q (fun x => F x * dbarX hq j G x) z +
      pushF q (fun x => dbarX hq j F x * G x) z =
      SCV.dbarJ j (pushF q fun x => F x * G x) z := fun z => by
    rw [← pushF_add hfin, ← pushF_dbarX hΩ hq hfin hsurj hH hcH j z]
    congr 1; funext x
    simp only [Pi.add_apply, dbarX_mul hΩ hq hF hG j x]
    ring
  have h0 := integral_dbarJ_test (isTestOn_pushF hΩ hq hfin hsurj hH hcH).1.1
    (isTestOn_pushF hΩ hq hfin hsurj hH hcH).1.2 j
  simp_rw [← hsum] at h0
  rw [integral_add (hi1.1.continuous.integrable_of_hasCompactSupport hi1.2)
    (hi2.1.continuous.integrable_of_hasCompactSupport hi2.2)] at h0
  exact eq_neg_of_add_eq_zero_left h0

end RDom

end StableAdams.EtaleHomotopyType
