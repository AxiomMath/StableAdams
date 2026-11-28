module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeProductFormula
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.SmashToSphereBar
public import StableAdams.Topology.Sphere.NonAntipodalHomotopy
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized cone product `|τ| : E^{m+1} → 𝒟^{m+1}` is a homotopy equivalence

* `label_total`, `labelMinN_eq_some`: interval labels `[s] → [1]` are monotone, so their `1`-sets are nested and
  the minimum label is one of the labels;
* `tau_le_of`, `tau_labelMinN_le`: the interval coordinate of the minimum label is the least of the interval
  coordinates;
* **`good_tau`**: for every point `x` of the realized `E^{m+1}`, the `𝒟 → 𝕊` image of `|τ| x` and the `E → 𝕊` image
  of `x` are both `∞`, or both finite with nonnegative inner product (they are `T⁻¹ v` and `(τ_k⁻¹ v_k)_k` with
  `0 < T ≤ τ_k`);
* **`tauHE`**: the actual realized map `fXr (sphereTauHom SpecC)` in grade `m + 1` is a homotopy equivalence
  (`heOfComp` with `xrToCS_he` and `xeToCS_he`).
-/

noncomputable section

open CategoryTheory Opposite Topology OnePoint StableAdams.SimplicialSpaceRealization StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {s : SimplexCategory}

/-! ### Nested labels -/

theorem label_total (a b : s ⟶ SimplexCategory.mk 1) :
    (∀ r, a.toOrderHom r = 1 → b.toOrderHom r = 1) ∨ (∀ r, b.toOrderHom r = 1 → a.toOrderHom r = 1) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  simp only [not_forall] at h1 h2
  obtain ⟨r1, ha1, hb1⟩ := h1
  obtain ⟨r2, hb2, ha2⟩ := h2
  rcases le_total r1 r2 with h12 | h21
  · exact ha2 (le_antisymm (Fin.le_last _) (ha1 ▸ a.toOrderHom.monotone h12))
  · exact hb1 (le_antisymm (Fin.le_last _) (hb2 ▸ b.toOrderHom.monotone h21))

/-- **The minimum label is one of the labels.** -/
theorem labelMinN_eq_some (m : ℕ) (c : Fin (m + 1) → (s ⟶ SimplexCategory.mk 1)) :
    ∃ j, ∀ r, (labelMinN m c).toOrderHom r = 1 ↔ (c j).toOrderHom r = 1 := by
  classical
  let S : Fin (m + 1) → Finset (Fin (s.len + 1)) := fun k => Finset.univ.filter fun r => (c k).toOrderHom r = 1
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun k => (S k).card) Finset.univ_nonempty
  refine ⟨j, fun r => ?_⟩
  rw [labelMinN_apply_eq_one]
  refine ⟨fun h => h j, fun h k => ?_⟩
  rcases label_total (c j) (c k) with hjk | hkj
  · exact hjk r h
  · have hsub : S k ⊆ S j := fun r' hr' => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      exact hkj r' hr'
    have heq : S k = S j := Finset.eq_of_subset_of_card_le hsub (hj k (Finset.mem_univ _))
    have hr : r ∈ S j := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
    rw [← heq] at hr
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hr

theorem tau_le_of {a b : s ⟶ SimplexCategory.mk 1} (h : ∀ r, a.toOrderHom r = 1 → b.toOrderHom r = 1)
    (t : Δ.{0} s) : (StableAdams.SimplicialSpaceRealization.tau a t : ℝ) ≤ StableAdams.SimplicialSpaceRealization.tau b t := by
  change ∑ i ∈ Finset.univ.filter (fun i => a i = 1), coord t i ≤ ∑ i ∈ Finset.univ.filter (fun i => b i = 1), coord t i
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact h r hr
  · intro i _ _
    exact coord_nonneg t i

theorem tau_labelMinN_le (m : ℕ) (c : Fin (m + 1) → (s ⟶ SimplexCategory.mk 1)) (t : Δ.{0} s) (k : Fin (m + 1)) :
    (StableAdams.SimplicialSpaceRealization.tau (labelMinN m c) t : ℝ) ≤ StableAdams.SimplicialSpaceRealization.tau (c k) t :=
  tau_le_of (fun r h => (labelMinN_apply_eq_one m c r).1 h k) t

theorem tau_labelMinN_eq (m : ℕ) (c : Fin (m + 1) → (s ⟶ SimplexCategory.mk 1)) (t : Δ.{0} s) :
    ∃ j, StableAdams.SimplicialSpaceRealization.tau (labelMinN m c) t = StableAdams.SimplicialSpaceRealization.tau (c j) t := by
  obtain ⟨j, hj⟩ := labelMinN_eq_some m c
  exact ⟨j, by rw [label_ext hj]⟩

/-! ### The factor coordinates -/

/-- The interval coordinate of a complement coordinate of `D^1_s` at a simplex point. -/
def tauOf (c : DCompl 1 s) (t : Δ.{0} s) : unitInterval := StableAdams.SimplicialSpaceRealization.tau (labOf c) t

theorem c1_fwd_ne (c : DCompl 1 s) (t : Δ.{0} s) (h : (tauOf c t : ℝ) ≠ 0) :
    c1 (fwdFun (punctIncl 1) s (Sum.inr (dKappa s c), t)) =
      ((fun _ => (((tauOf c t : ℝ)⁻¹ : ℝ) : ℂ) * valOf c : Fin 1 → ℂ) : CS (Fin 1)) := by
  rcases c with a | ⟨l, v⟩
  · have h1 : tauOf (Sum.inl a : DCompl 1 s) t = 1 :=
      StableAdams.SimplicialSpaceRealization.tau_const_one _ (labelOne_isConst1 s) t
    change mcToCS 0 (mcA a) = _
    rw [mcToCS_mcA, h1]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp [valOf]
  · change mcToCS 0 (mcU v (tauOf (Sum.inr (l, v) : DCompl 1 s) t)) = _
    rw [mcToCS_mcU 0 v _ h]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp [valOf]

theorem c1_fwd_zero (c : DCompl 1 s) (t : Δ.{0} s) (h : (tauOf c t : ℝ) = 0) :
    c1 (fwdFun (punctIncl 1) s (Sum.inr (dKappa s c), t)) = ∞ := by
  rcases c with a | ⟨l, v⟩
  · have h1 : tauOf (Sum.inl a : DCompl 1 s) t = 1 :=
      StableAdams.SimplicialSpaceRealization.tau_const_one _ (labelOne_isConst1 s) t
    rw [h1] at h
    exact absurd h one_ne_zero
  · have h0 : tauOf (Sum.inr (l, v) : DCompl 1 s) t = 0 := Subtype.ext h
    change mcToCS 0 (mcU v (tauOf (Sum.inr (l, v) : DCompl 1 s) t)) = _
    rw [h0, mcU_zero]
    exact mcToCS_base 0

theorem re_conj_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℂ) :
    0 ≤ ((starRingEnd ℂ) ((a : ℂ) * v) * ((b : ℂ) * v)).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, map_mul, Complex.conj_ofReal]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg v.re), mul_nonneg (mul_nonneg ha hb) (sq_nonneg v.im)]

/-! ### The pointwise comparison -/

variable (m : ℕ)

/-- The actual realized cone product `|τ|` in grade `m + 1`. -/
def fXrTau : C(enBlock.Xr (m + 1), dglBlock.Xr (m + 1)) :=
  ⟨BlockPres.fXr (sphereTauHom SpecC) enBlock dglBlock (m + 1), BlockPres.continuous_fXr _ _⟩

theorem xeToCS_ptR : xeToCS m (enBlock.ptR (m + 1)) = ∞ := by
  change eToCS m (enBlock.toMSmash (m + 1) (enBlock.ptR (m + 1))) = ∞
  rw [BlockPres.toMSmash_ptR]
  change eToCS m (smashOf fun _ => (mcBase : MCone (punctIncl 1))) = ∞
  rw [eToCS_smashOf]
  exact opMap_of_eq (j := 0) c1_base

theorem eucCS_symm_coe (w : Fin (m + 1) → ℂ) :
    (eucCS m).symm (w : CS (Fin (m + 1))) = (((EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm w :
      EuclideanSpace ℂ (Fin (m + 1))) : OnePoint (EuclideanSpace ℂ (Fin (m + 1)))) := rfl

theorem eucCS_symm_infty : (eucCS m).symm (∞ : CS (Fin (m + 1))) = ∞ := rfl

theorem good_coe {T : ℝ} (hT : 0 < T) (τ' : Fin (m + 1) → ℝ) (hτ : ∀ k, 0 < τ' k) (v : Fin (m + 1) → ℂ) :
    Good ((eucCS m).symm (((fun k => ((T⁻¹ : ℝ) : ℂ) * v k) : Fin (m + 1) → ℂ) : CS (Fin (m + 1))))
      ((eucCS m).symm (((fun k => (((τ' k)⁻¹ : ℝ) : ℂ) * v k) : Fin (m + 1) → ℂ) : CS (Fin (m + 1)))) := by
  rw [eucCS_symm_coe, eucCS_symm_coe]
  refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun k _ => ?_
  change 0 ≤ inner ℝ (((T⁻¹ : ℝ) : ℂ) * v k) ((((τ' k)⁻¹ : ℝ) : ℂ) * v k)
  rw [Complex.inner, mul_comm]
  exact re_conj_mul_nonneg (inv_nonneg.2 hT.le) (inv_nonneg.2 (hτ k).le) (v k)

/-- **The `𝒟 → 𝕊` image of `|τ| x` and the `E → 𝕊` image of `x` are a good pair.** -/
theorem good_tau (x : enBlock.Xr (m + 1)) :
    Good ((eucCS m).symm (xrToCS m (fXrTau m x))) ((eucCS m).symm (xeToCS m x)) := by
  obtain ⟨s, t, y, rfl⟩ := BlockPres.common1 (B := enBlock) x
  rcases hp : EPowHomeo s m y with ⟨⟨⟩⟩ | y'
  · have hb : (EPowHomeo s m).symm (Sum.inl ()) = PEN.ptAn (m + 1) (op s) :=
      Subtype.ext ((SplitSimplicial.powPtCoord_symm_base _ _ m).symm)
    have hy : y = PEN.ptAn (m + 1) (op s) :=
      ((EPowHomeo s m).symm_apply_apply y).symm.trans ((congrArg (EPowHomeo s m).symm hp).trans hb)
    rw [hy, ← BlockPres.ptR_eq]
    change Good ((eucCS m).symm (xrToCS m (BlockPres.fXr (sphereTauHom SpecC) enBlock dglBlock (m + 1)
      (enBlock.ptR (m + 1))))) _
    rw [BlockPres.fXr_ptR, xrToCS_ptR, xeToCS_ptR, eucCS_symm_infty]
    exact Or.inl ⟨rfl, rfl⟩
  · have hy : y = (EPowHomeo s m).symm (Sum.inr y') :=
      ((EPowHomeo s m).symm_apply_apply y).symm.trans (congrArg (EPowHomeo s m).symm hp)
    have hτ := DPtHomeo_tau m y'
    rw [← hy] at hτ
    set c : Fin (m + 1) → (s ⟶ SimplexCategory.mk 1) := fun j => labOf (y' j) with hc
    set T : unitInterval := StableAdams.SimplicialSpaceRealization.tau (labelMinN m c) t with hT
    have hA : xeToCS m (enBlock.mkR s y t) =
        opMap fun j => c1 (fwdFun (punctIncl 1) s (Sum.inr (dKappa s (y' j)), t)) := by
      change eToCS m (fwdS (eFam m) s (EConeHomeo m s y, t)) = _
      rw [hy, EConeHomeo_tuple, fwdS_smashOf, eToCS_smashOf]
    have hB0 : (T : ℝ) = 0 → xrToCS m (fXrTau m (enBlock.mkR s y t)) = ∞ := by
      intro h0
      change xrToCS m (dglBlock.mkR s (GradedPermCat.fXAn (sphereTauHom SpecC) y) t) = ∞
      rw [xrToCS_eq, xrMC_mkR]
      rcases hτ with ⟨h1, he⟩ | ⟨l, v, hl, -, he⟩
      · exfalso
        have : T = 1 := StableAdams.SimplicialSpaceRealization.tau_const_one _ h1 t
        rw [this] at h0
        exact one_ne_zero h0
      · change mcToCS m (fwdFun (punctIncl (m + 1)) s
          (Sum.map id (Sum.map id (Prod.map (labHomeo s) id)) (DPtHomeo (m + 1) s _), t)) = ∞
        rw [he]
        change mcToCS m (mcU v (StableAdams.SimplicialSpaceRealization.tau l.1 t)) = ∞
        rw [hl, show StableAdams.SimplicialSpaceRealization.tau (labelMinN m fun j => labOf (y' j)) t = 0 from Subtype.ext h0, mcU_zero]
        exact mcToCS_base m
    have hB1 : (T : ℝ) ≠ 0 → xrToCS m (fXrTau m (enBlock.mkR s y t)) =
        (((fun k => (((T : ℝ)⁻¹ : ℝ) : ℂ) * valOf (y' k)) : Fin (m + 1) → ℂ) : CS (Fin (m + 1))) := by
      intro hT0
      change xrToCS m (dglBlock.mkR s (GradedPermCat.fXAn (sphereTauHom SpecC) y) t) = _
      rw [xrToCS_eq, xrMC_mkR]
      rcases hτ with ⟨h1, he⟩ | ⟨l, v, hl, hv, he⟩
      · have h1' : T = 1 := StableAdams.SimplicialSpaceRealization.tau_const_one _ h1 t
        change mcToCS m (fwdFun (punctIncl (m + 1)) s
          (Sum.map id (Sum.map id (Prod.map (labHomeo s) id)) (DPtHomeo (m + 1) s _), t)) = _
        rw [he]
        change mcToCS m (mcA _) = _
        rw [mcToCS_mcA, h1']
        congr 1
        funext k
        simp
      · change mcToCS m (fwdFun (punctIncl (m + 1)) s
          (Sum.map id (Sum.map id (Prod.map (labHomeo s) id)) (DPtHomeo (m + 1) s _), t)) = _
        rw [he]
        change mcToCS m (mcU v (StableAdams.SimplicialSpaceRealization.tau l.1 t)) = _
        have hlT : StableAdams.SimplicialSpaceRealization.tau l.1 t = T := by rw [hl]
        rw [hlT, mcToCS_mcU m v T hT0]
        congr 1
        funext k
        rw [Pi.smul_apply, hv, smul_eq_mul, Complex.ofReal_inv]
    have hle : ∀ k, (T : ℝ) ≤ tauOf (y' k) t := fun k => tau_labelMinN_le m c t k
    obtain ⟨j0, hj0⟩ := tau_labelMinN_eq m c t
    by_cases hT0 : (T : ℝ) = 0
    · rw [hB0 hT0, hA, opMap_of_eq (j := j0) (c1_fwd_zero (y' j0) t (by
        change ((StableAdams.SimplicialSpaceRealization.tau (c j0) t : unitInterval) : ℝ) = 0
        rw [← hj0]; exact hT0)), eucCS_symm_infty]
      exact Or.inl ⟨rfl, rfl⟩
    · have hTpos : 0 < (T : ℝ) := lt_of_le_of_ne T.2.1 (Ne.symm hT0)
      have hpos : ∀ k, 0 < (tauOf (y' k) t : ℝ) := fun k => hTpos.trans_le (hle k)
      rw [hB1 hT0, hA]
      rw [show (fun j => c1 (fwdFun (punctIncl 1) s (Sum.inr (dKappa s (y' j)), t))) =
          fun j => (((fun _ => (((tauOf (y' j) t : ℝ)⁻¹ : ℝ) : ℂ) * valOf (y' j)) : Fin 1 → ℂ) :
            OnePoint (Fin 1 → ℂ)) from funext fun j => c1_fwd_ne (y' j) t (hpos j).ne', opMap_coe]
      exact good_coe m hTpos (fun k => (tauOf (y' k) t : ℝ)) hpos (fun k => valOf (y' k))

/-! ### The homotopy equivalence -/

theorem homotopic_tau :
    ContinuousMap.Homotopic ((xrToCS_he m).toFun.comp (fXrTau m)) (xeToCS_he m).toFun := by
  rw [xrToCS_he_toFun]
  let f : C(enBlock.Xr (m + 1), OnePoint (EuclideanSpace ℂ (Fin (m + 1)))) :=
    ((eucCS m).symm : C(CS (Fin (m + 1)), _)).comp ((xrToCS m).comp (fXrTau m))
  let g : C(enBlock.Xr (m + 1), OnePoint (EuclideanSpace ℂ (Fin (m + 1)))) :=
    ((eucCS m).symm : C(CS (Fin (m + 1)), _)).comp (xeToCS m)
  have hfg : ContinuousMap.Homotopic f g := homotopic_of_good f g (good_tau m)
  have hf : (xrToCS m).comp (fXrTau m) = ((eucCS m : _ ≃ₜ _) : C(_, CS (Fin (m + 1)))).comp f := by
    ext x; simp [f]
  have hg : (xeToCS_he m).toFun = ((eucCS m : _ ≃ₜ _) : C(_, CS (Fin (m + 1)))).comp g := by
    ext x; simp [g]; rfl
  rw [hf, hg]
  exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) hfg

/-- **The actual realized cone product `|τ| : E^{m+1} → 𝒟^{m+1}` is a homotopy equivalence.** -/
def tauHE : ContinuousMap.HomotopyEquiv (enBlock.Xr (m + 1)) (dglBlock.Xr (m + 1)) :=
  heOfComp (fXrTau m) (xrToCS_he m) (xeToCS_he m) (homotopic_tau m)

theorem tauHE_toFun : (tauHE m).toFun = fXrTau m := rfl

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
