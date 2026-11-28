module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Measure
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Sheet
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.Cutoff
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TopologicalSupport
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CompactSupportMemLp
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.MorreyKohnHormander
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Weak equations for chart pieces

Let `χ` be smooth on `X`, compactly supported in `sec x '' K` with `K ⊆ W` compact. For data `b, w`
on `X` with weak divergence `∑ⱼ ∂ⱼ bⱼ = w`, the chart pieces `p_*(χ bⱼ)` have weak divergence
`p_*(χ w + ∑ⱼ bⱼ ∂ⱼχ)` on `ℂⁿ` (`weak_div_piece`). The analogous statement for `∂̄` is
`weak_dbar_piece`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  {x : X} {W K : Set (Fin n → ℂ)} (hW : IsOpen W)
  (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
  (hK : IsCompact K) (hKW : K ⊆ W) {χ : X → ℂ} (hχ : NiceX hq χ)
  (hχK : tsupport χ ⊆ sec hq x '' K)

include hWs hKW hχK in
lemma chi_vanish_sheet {y : X} (hy : y ∉ sheet hq x W) : χ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (image_mono hKW (hχK h))

include hWs hKW hχK in
lemma pushF_chi_vanish (F : X → ℂ) {z : Fin n → ℂ} (hz : z ∉ K) :
    pushF q (fun y => χ y * F y) z = 0 := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  refine pushF_eq_zero fun y hy => ?_
  rw [image_eq_zero_of_notMem_tsupport (f := χ) fun h => ?_, zero_mul]
  obtain ⟨z', hz', rfl⟩ := hχK h
  apply hz
  rw [← hy]
  have : ((q (sec hq x z') : Ω) : Fin n → ℂ) = z' := q_secB hq (q x) ⟨x, rfl⟩ (hWs (hKW hz'))
  rw [this]
  exact hz'

include hfin hWs in
/-- **Fibre sums against lifts.** -/
lemma pushF_mul_lb' {F : X → ℂ} (hF : ∀ y ∉ sheet hq x W, F y = 0) {G : (Fin n → ℂ) → ℂ}
    (z : Fin n → ℂ) : pushF q (fun y => F y * lb hq x W G y) z = pushF q F z * G z := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  rw [pushF_of_sheet hq hfin hWs (fun y hy => by simp [hF y hy]) z,
    pushF_of_sheet hq hfin hWs hF z]
  by_cases hz : z ∈ W
  · rw [indicator_of_mem hz, indicator_of_mem hz, lb_of_mem hq ⟨z, hz, rfl⟩]
    congr 1
    exact congrArg G (q_secB hq (q x) ⟨x, rfl⟩ (hWs hz))
  · simp [indicator_of_notMem hz]

include hWs hKW in
lemma pushF_vanish_of_support {F : X → ℂ} (hF : ∀ y, F y ≠ 0 → y ∈ sec hq x '' K)
    {z : Fin n → ℂ} (hz : z ∉ K) : pushF q F z = 0 := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  refine pushF_eq_zero fun y hy => by_contra fun h => ?_
  obtain ⟨z', hz', rfl⟩ := hF y h
  apply hz
  rw [← hy]
  have : ((q (sec hq x z') : Ω) : Fin n → ℂ) = z' := q_secB hq (q x) ⟨x, rfl⟩ (hWs (hKW hz'))
  rw [this]
  exact hz'

include hχK in
lemma chi_support {F : X → ℂ} {y : X} (h : χ y * F y ≠ 0) : y ∈ sec hq x '' K :=
  hχK (subset_tsupport _ (left_ne_zero_of_mul h))

variable [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hΩ hfin in
lemma integrable_mul_niceX {F G : X → ℂ} (hF : MemLp F 2 (muX hΩ hq hsurj hne))
    (hG : NiceX hq G) : Integrable (fun y => F y * G y) (muX hΩ hq hsurj hne) :=
  hF.integrable_mul (memLp_niceX hΩ hfin hsurj hne hG)

include hΩ hfin in
lemma integrable_pushF_mul_niceX {F G : X → ℂ} (hF : MemLp F 2 (muX hΩ hq hsurj hne))
    (hG : NiceX hq G) : Integrable (pushF q fun y => F y * G y) :=
  integrable_pushF_of_muX hΩ hq hfin hsurj hne (integrable_mul_niceX hΩ hq hfin hsurj hne hF hG)

set_option maxHeartbeats 1600000 in
include hΩ hfin hW hWs hK hKW hχ hχK in
/-- **The weak divergence of chart pieces.** -/
theorem weak_div_piece {b : Fin n → X → ℂ} (hb : ∀ j, MemLp (b j) 2 (muX hΩ hq hsurj hne))
    {w : X → ℂ} (hw : MemLp w 2 (muX hΩ hq hsurj hne))
    (hD : ∀ u, NiceX hq u → ∑ j, ∫ z, pushF q (fun y => b j y * dzX hq j u y) z =
      -∫ z, pushF q (fun y => w y * u y) z)
    (v : (Fin n → ℂ) → ℂ) (hv : IsTest v) :
    ∑ j, ∫ z, pushF q (fun y => χ y * b j y) z * dzJ j v z =
      -∫ z, pushF q (fun y => χ y * w y + ∑ k, b k y * dzX hq k χ y) z * v z := by
  classical
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  obtain ⟨τ, hτ, hτc, hτW, hτ1, -⟩ := exists_cutoff hW hK hKW
  set G : (Fin n → ℂ) → ℂ := fun z => phC τ z * v z
  have hG : IsTest G := ⟨(Complex.ofRealCLM.contDiff.comp hτ).mul hv.1, hv.2.mul_left⟩
  have hGW : tsupport G ⊆ W := (tsupport_mul_subset_left.trans (tsupport_phC τ).le).trans hτW
  have hGv : ∀ z ∈ K, G =ᶠ[𝓝 z] v := fun z hz => by
    filter_upwards [(hτ1.filter_mono (nhds_le_nhdsSet hz))] with y hy
    simp [G, phC, hy]
  set uh := lb hq x W G
  have huh : NiceX hq uh := niceX_lb hΩ hq hW hWs hGW hG
  -- the left side
  have hL : ∀ j, ∫ z, pushF q (fun y => χ y * b j y) z * dzJ j v z =
      (∫ z, pushF q (fun y => b j y * dzX hq j (fun y => χ y * uh y) y) z) -
        ∫ z, pushF q (fun y => b j y * (dzX hq j χ y * uh y)) z := by
    intro j
    rw [← integral_sub (integrable_pushF_mul_niceX hΩ hq hfin hsurj hne (hb j)
      (NiceX.dzX hΩ hq (NiceX.mul_left hq hχ.1 huh) j))
      (integrable_pushF_mul_niceX hΩ hq hfin hsurj hne (hb j)
        (NiceX.mul_right hq (NiceX.dzX hΩ hq hχ j) huh.1))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← pushF_sub hfin]
    have h1 : pushF q (fun y => χ y * b j y) z * dzJ j v z =
        pushF q (fun y => χ y * b j y) z * dzJ j G z := by
      by_cases hz : z ∈ K
      · rw [dzJ_congr j (hGv z hz)]
      · rw [pushF_chi_vanish hq hWs hKW hχK _ hz, zero_mul, zero_mul]
    rw [h1]
    have h2 := pushF_mul_lb' hq hfin hWs (F := fun y => χ y * b j y) (fun y hy => by
        simp [chi_vanish_sheet hq hWs hKW hχK hy]) (G := dzJ j G) z
    rw [← h2]
    congr 1; funext y
    rw [← dzX_lb hΩ hq hW hWs hGW j y, dzX_mul hΩ hq hχ.1 huh.1 j y]
    ring
  -- the right side
  set H : X → ℂ := fun y => χ y * w y + ∑ k, b k y * dzX hq k χ y
  have hHs : ∀ y ∉ sheet hq x W, H y = 0 := fun y hy => by
    have h1 := chi_vanish_sheet hq hWs hKW hχK hy
    have h2 : ∀ k, dzX hq k χ y = 0 := fun k =>
      opX_eq_zero_of_notMem hΩ hq (isLocalOp_dzJ k) (fun z => by simp [dzJ])
        (fun h => hy (image_mono hKW (hχK h)))
    simp [H, h1, h2]
  have hHK : ∀ y, H y ≠ 0 → y ∈ sec hq x '' K := fun y hy => by
    by_contra hyK
    apply hy
    have hyt : y ∉ tsupport χ := fun h => hyK (hχK h)
    have h1 : χ y = 0 := image_eq_zero_of_notMem_tsupport hyt
    have h2 : ∀ k, dzX hq k χ y = 0 := fun k =>
      opX_eq_zero_of_notMem hΩ hq (isLocalOp_dzJ k) (fun z => by simp [dzJ]) hyt
    simp [H, h1, h2]
  have hR : ∫ z, pushF q H z * v z = ∫ z, pushF q (fun y => H y * uh y) z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [pushF_mul_lb' hq hfin hWs hHs]
    by_cases hz : z ∈ K
    · rw [(hGv z hz).self_of_nhds]
    · rw [pushF_vanish_of_support hq hWs hKW hHK hz, zero_mul, zero_mul]
  have hR2 : ∫ z, pushF q (fun y => H y * uh y) z =
      (∫ z, pushF q (fun y => w y * (χ y * uh y)) z) +
        ∑ k, ∫ z, pushF q (fun y => b k y * (dzX hq k χ y * uh y)) z := by
    rw [← integral_finsetSum _ fun k _ => integrable_pushF_mul_niceX hΩ hq hfin hsurj hne (hb k)
      (NiceX.mul_right hq (NiceX.dzX hΩ hq hχ k) huh.1),
      ← integral_add (integrable_pushF_mul_niceX hΩ hq hfin hsurj hne hw
        (NiceX.mul_left hq hχ.1 huh))
        (integrable_finsetSum _ fun k _ => integrable_pushF_mul_niceX hΩ hq hfin hsurj hne (hb k)
          (NiceX.mul_right hq (NiceX.dzX hΩ hq hχ k) huh.1))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← pushF_sum hfin, ← pushF_add hfin]
    congr 1; funext y
    simp only [H, Pi.add_apply, Finset.sum_mul, add_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun j _ => hL j, Finset.sum_sub_distrib,
    hD (fun y => χ y * uh y) (NiceX.mul_left hq hχ.1 huh), hR, hR2]
  ring

set_option maxHeartbeats 1600000 in
include hΩ hfin hW hWs hK hKW hχ hχK in
/-- **The weak `∂̄` of chart pieces.** -/
theorem weak_dbar_piece {b : Fin n → X → ℂ} (hb : ∀ j, MemLp (b j) 2 (muX hΩ hq hsurj hne))
    {cc : Fin n → Fin n → X → ℂ} (hcc : ∀ j k, MemLp (cc j k) 2 (muX hΩ hq hsurj hne))
    (hC : ∀ j k u, NiceX hq u →
      ∫ z, pushF q (fun y => b k y * dbarX hq j u y - b j y * dbarX hq k u y) z =
        -∫ z, pushF q (fun y => cc j k y * u y) z)
    (j k : Fin n) (v : (Fin n → ℂ) → ℂ) (hv : IsTest v) :
    ∫ z, (pushF q (fun y => χ y * b k y) z * SCV.dbarJ j v z -
        pushF q (fun y => χ y * b j y) z * SCV.dbarJ k v z) =
      -∫ z, pushF q (fun y => χ y * cc j k y +
        (b k y * dbarX hq j χ y - b j y * dbarX hq k χ y)) z * v z := by
  classical
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  obtain ⟨τ, hτ, hτc, hτW, hτ1, -⟩ := exists_cutoff hW hK hKW
  set G : (Fin n → ℂ) → ℂ := fun z => phC τ z * v z
  have hG : IsTest G := ⟨(Complex.ofRealCLM.contDiff.comp hτ).mul hv.1, hv.2.mul_left⟩
  have hGW : tsupport G ⊆ W := (tsupport_mul_subset_left.trans (tsupport_phC τ).le).trans hτW
  have hGv : ∀ z ∈ K, G =ᶠ[𝓝 z] v := fun z hz => by
    filter_upwards [(hτ1.filter_mono (nhds_le_nhdsSet hz))] with y hy
    simp [G, phC, hy]
  set uh := lb hq x W G
  have huh : NiceX hq uh := niceX_lb hΩ hq hW hWs hGW hG
  have hχu : NiceX hq fun y => χ y * uh y := NiceX.mul_left hq hχ.1 huh
  have hint : ∀ (F : X → ℂ), MemLp F 2 (muX hΩ hq hsurj hne) → ∀ G' : X → ℂ, NiceX hq G' →
      Integrable (pushF q fun y => F y * G' y) := fun F hF G' hG' =>
    integrable_pushF_mul_niceX hΩ hq hfin hsurj hne hF hG'
  have hbs : ∀ l, ∀ y ∉ sheet hq x W, χ y * b l y = 0 := fun l y hy => by
    simp [chi_vanish_sheet hq hWs hKW hχK hy]
  -- the left side
  have hL : ∫ z, (pushF q (fun y => χ y * b k y) z * SCV.dbarJ j v z -
        pushF q (fun y => χ y * b j y) z * SCV.dbarJ k v z) =
      (∫ z, pushF q (fun y => b k y * dbarX hq j (fun y => χ y * uh y) y -
        b j y * dbarX hq k (fun y => χ y * uh y) y) z) -
      ((∫ z, pushF q (fun y => b k y * (dbarX hq j χ y * uh y)) z) -
        ∫ z, pushF q (fun y => b j y * (dbarX hq k χ y * uh y)) z) := by
    have hI1 : Integrable (pushF q fun y => b k y * dbarX hq j (fun y => χ y * uh y) y -
        b j y * dbarX hq k (fun y => χ y * uh y) y) := by
      have := (hint _ (hb k) _ (NiceX.dbarX hΩ hq hχu j)).sub
        (hint _ (hb j) _ (NiceX.dbarX hΩ hq hχu k))
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]; rw [← pushF_sub hfin]
    have hI2 := hint _ (hb k) _ (NiceX.mul_right hq (NiceX.dbarX hΩ hq hχ j) huh.1)
    have hI3 := hint _ (hb j) _ (NiceX.mul_right hq (NiceX.dbarX hΩ hq hχ k) huh.1)
    have hI23 : Integrable fun z => pushF q (fun y => b k y * (dbarX hq j χ y * uh y)) z -
        pushF q (fun y => b j y * (dbarX hq k χ y * uh y)) z := hI2.sub hI3
    rw [← integral_sub hI2 hI3, ← integral_sub hI1 hI23]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [← pushF_sub hfin, ← pushF_sub hfin]
    have h1 : ∀ l (D : Fin n → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ),
        (∀ l', D l' = SCV.dbarJ l') →
        pushF q (fun y => χ y * b l y) z * D j v z =
          pushF q (fun y => χ y * b l y) z * D j G z := by
      intro l D hD'
      by_cases hz : z ∈ K
      · rw [hD', dbarJ_congr j (hGv z hz)]
      · rw [pushF_chi_vanish hq hWs hKW hχK _ hz, zero_mul, zero_mul]
    have h1k : pushF q (fun y => χ y * b k y) z * SCV.dbarJ j v z =
        pushF q (fun y => χ y * b k y) z * SCV.dbarJ j G z := by
      by_cases hz : z ∈ K
      · rw [dbarJ_congr j (hGv z hz)]
      · rw [pushF_chi_vanish hq hWs hKW hχK _ hz, zero_mul, zero_mul]
    have h1j : pushF q (fun y => χ y * b j y) z * SCV.dbarJ k v z =
        pushF q (fun y => χ y * b j y) z * SCV.dbarJ k G z := by
      by_cases hz : z ∈ K
      · rw [dbarJ_congr k (hGv z hz)]
      · rw [pushF_chi_vanish hq hWs hKW hχK _ hz, zero_mul, zero_mul]
    rw [h1k, h1j, ← pushF_mul_lb' hq hfin hWs (hbs k), ← pushF_mul_lb' hq hfin hWs (hbs j),
      ← pushF_sub hfin]
    congr 1; funext y
    rw [← dbarX_lb hΩ hq hW hWs hGW j y, ← dbarX_lb hΩ hq hW hWs hGW k y,
      dbarX_mul hΩ hq hχ.1 huh.1 j y, dbarX_mul hΩ hq hχ.1 huh.1 k y]
    ring
  -- the right side
  set H : X → ℂ := fun y => χ y * cc j k y + (b k y * dbarX hq j χ y - b j y * dbarX hq k χ y)
  have hdv : ∀ l, ∀ y, y ∉ tsupport χ → dbarX hq l χ y = 0 := fun l y hy =>
    opX_eq_zero_of_notMem hΩ hq (isLocalOp_dbarJ l)
      (fun z => dbarJ_of_eventually_zero l (Eventually.of_forall fun _ => rfl)) hy
  have hHs : ∀ y ∉ sheet hq x W, H y = 0 := fun y hy => by
    have hyt : y ∉ tsupport χ := fun h => hy (image_mono hKW (hχK h))
    simp [H, image_eq_zero_of_notMem_tsupport hyt, hdv j y hyt, hdv k y hyt]
  have hHK : ∀ y, H y ≠ 0 → y ∈ sec hq x '' K := fun y hy => by
    by_contra hyK
    apply hy
    have hyt : y ∉ tsupport χ := fun h => hyK (hχK h)
    simp [H, image_eq_zero_of_notMem_tsupport hyt, hdv j y hyt, hdv k y hyt]
  have hR : ∫ z, pushF q H z * v z = ∫ z, pushF q (fun y => H y * uh y) z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [pushF_mul_lb' hq hfin hWs hHs]
    by_cases hz : z ∈ K
    · rw [(hGv z hz).self_of_nhds]
    · rw [pushF_vanish_of_support hq hWs hKW hHK hz, zero_mul, zero_mul]
  have hR2 : ∫ z, pushF q (fun y => H y * uh y) z =
      (∫ z, pushF q (fun y => cc j k y * (χ y * uh y)) z) +
        ((∫ z, pushF q (fun y => b k y * (dbarX hq j χ y * uh y)) z) -
          ∫ z, pushF q (fun y => b j y * (dbarX hq k χ y * uh y)) z) := by
    have hI2 := hint _ (hb k) _ (NiceX.mul_right hq (NiceX.dbarX hΩ hq hχ j) huh.1)
    have hI3 := hint _ (hb j) _ (NiceX.mul_right hq (NiceX.dbarX hΩ hq hχ k) huh.1)
    have hI23 : Integrable fun z => pushF q (fun y => b k y * (dbarX hq j χ y * uh y)) z -
        pushF q (fun y => b j y * (dbarX hq k χ y * uh y)) z := hI2.sub hI3
    rw [← integral_sub hI2 hI3, ← integral_add (hint _ (hcc j k) _ hχu) hI23]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [← pushF_sub hfin, ← pushF_add hfin]
    congr 1; funext y
    simp only [H, Pi.add_apply]
    ring
  rw [hL, hC j k (fun y => χ y * uh y) hχu, hR, hR2]
  ring

end RDom

end StableAdams.EtaleHomotopyType
