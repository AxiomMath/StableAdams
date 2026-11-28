module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import StableAdams.Topology.Algebra.UnitaryGroup.CoordinateStabilizer
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Symmetric polynomials vanishing on a coordinate hyperplane

`resPoly i₀ : ℚ[X_i : i ∈ ι] → ℚ[X_i : i ≠ i₀]` sets `X_{i₀} = 0`.  A symmetric polynomial `h` with
`resPoly i₀ h = 0` only has monomials in which every variable occurs.  Hence a homogeneous such `h`
vanishes in degree `< |ι|` and is a multiple of `e_{|ι|} = ∏ X_i` in degree `|ι|`.  Also
`resPoly i₀ e_k = e_k`.
-/

noncomputable section

open MvPolynomial Finset

namespace StableAdams.ConnectiveComplexKTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)

/-- Setting `X_{i₀} = 0`. -/
abbrev resPoly : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial (Kap i₀) ℚ :=
  killCompl (Subtype.val_injective : Function.Injective (Subtype.val : Kap i₀ → ι))

variable {i₀}

theorem resPoly_X_ne (i : ι) (h : i ≠ i₀) : resPoly i₀ (X i) = X ⟨i, h⟩ := by
  rw [show (X i : MvPolynomial ι ℚ) = rename Subtype.val (X (⟨i, h⟩ : Kap i₀)) by rw [rename_X],
    killCompl_rename_app]

theorem resPoly_X_self : resPoly i₀ (X i₀) = 0 := by
  rw [X, killCompl_monomial_eq_zero_of_notMem_range _ (1 : ℚ) (a := i₀) (by simp)]
  rintro ⟨a, ha⟩
  exact a.2 ha

/-- Every variable occurs in every monomial of a symmetric polynomial killed by `resPoly i₀`. -/
theorem ne_zero_of_coeff {h : MvPolynomial ι ℚ} (hs : h.IsSymmetric) (hr : resPoly i₀ h = 0)
    {d : ι →₀ ℕ} (hd : h.coeff d ≠ 0) (i : ι) : d i ≠ 0 := by
  intro hdi
  let σ := Equiv.swap i i₀
  let d' := d.mapDomain σ
  have hcd : h.coeff d' = h.coeff d := by
    rw [show h.coeff d' = (rename σ h).coeff d' by rw [hs σ], coeff_rename_mapDomain _ σ.injective]
  have hd'i₀ : d' i₀ = 0 := by
    have := Finsupp.mapDomain_apply_of_injective σ.injective d i
    rw [show σ i = i₀ from Equiv.swap_apply_left i i₀] at this
    rw [this, hdi]
  have hsupp : ↑d'.support ⊆ Set.range (Subtype.val : Kap i₀ → ι) := by
    intro x hx
    have hx' : d' x ≠ 0 := Finsupp.mem_support_iff.1 hx
    have hne : x ≠ i₀ := fun h => hx' (h ▸ hd'i₀)
    exact ⟨⟨x, hne⟩, rfl⟩
  have key := coeff_killCompl (R := ℚ) (Subtype.val_injective : Function.Injective
    (Subtype.val : Kap i₀ → ι)) (p := h)
    (s := d'.comapDomain (Subtype.val : Kap i₀ → ι) Subtype.val_injective.injOn)
  rw [Finsupp.mapDomain_comapDomain _ Subtype.val_injective d' hsupp, hr, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, hcd] at key
  exact hd key.symm

theorem degree_eq_sum (d : ι →₀ ℕ) : d.degree = ∑ i, d i := by
  rw [Finsupp.degree]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi

theorem card_le_degree {d : ι →₀ ℕ} (h : ∀ i, d i ≠ 0) : Fintype.card ι ≤ d.degree := by
  rw [degree_eq_sum, Finset.card_univ.symm, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 (h i)

/-- **Low degrees.** -/
theorem eq_zero_of_sym {h : MvPolynomial ι ℚ} (hs : h.IsSymmetric) (hr : resPoly i₀ h = 0) {k : ℕ}
    (hh : h.IsHomogeneous k) (hk : k < Fintype.card ι) : h = 0 := by
  ext d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hd
  have h1 := hh hd
  have h2 := card_le_degree (ne_zero_of_coeff hs hr hd)
  rw [Finsupp.degree_eq_weight_one] at h2
  have : (Finsupp.weight 1) d = (Finsupp.weight fun _ : ι => (1 : ℕ)) d := rfl
  omega

/-- The exponent vector `(1, …, 1)`. -/
def onesF (ι : Type) [Fintype ι] : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

theorem prod_X_eq : (∏ i, X i : MvPolynomial ι ℚ) = MvPolynomial.monomial (onesF ι) (1 : ℚ) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [onesF]

theorem esymm_card : esymm ι ℚ (Fintype.card ι) = ∏ i, X i := by
  rw [esymm, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton]

/-- **Top degree.** -/
theorem eq_smul_esymm_of_sym {h : MvPolynomial ι ℚ} (hs : h.IsSymmetric) (hr : resPoly i₀ h = 0)
    (hh : h.IsHomogeneous (Fintype.card ι)) :
    h = C (h.coeff (onesF ι)) * esymm ι ℚ (Fintype.card ι) := by
  rw [esymm_card, prod_X_eq, C_mul_monomial, mul_one]
  ext d
  rw [coeff_monomial]
  split_ifs with hd
  · rw [hd]
  · by_contra hc
    apply hd
    have hpos := ne_zero_of_coeff hs hr hc
    have hdeg := hh hc
    have hw : (Finsupp.weight 1) d = (Finsupp.weight fun _ : ι => (1 : ℕ)) d := rfl
    rw [hw, ← Finsupp.degree_eq_weight_one, degree_eq_sum] at hdeg
    ext i
    change (1 : ℕ) = d i
    by_contra hne
    have hgt : 1 < d i := by have := hpos i; omega
    have : Fintype.card ι < ∑ j, d j := by
      rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
      exact Finset.sum_lt_sum (fun j _ => Nat.one_le_iff_ne_zero.2 (hpos j)) ⟨i, mem_univ i, hgt⟩
    omega

theorem resPoly_X_val (a : Kap i₀) : resPoly i₀ (X (a : ι)) = X a := resPoly_X_ne (a : ι) a.2

/-- **`e_k` restricts to `e_k`.** -/
theorem resPoly_esymm (k : ℕ) : resPoly i₀ (esymm ι ℚ k) = esymm (Kap i₀) ℚ k := by
  rw [esymm, esymm, map_sum]
  simp only [map_prod]
  rw [← Finset.sum_filter_add_sum_filter_not (powersetCard k univ) (fun t => i₀ ∈ t)]
  have h0 : ∑ t ∈ (powersetCard k (univ : Finset ι)).filter (fun t => i₀ ∈ t),
      ∏ i ∈ t, resPoly i₀ (X i) = 0 :=
    Finset.sum_eq_zero fun t ht => Finset.prod_eq_zero (Finset.mem_filter.1 ht).2 resPoly_X_self
  rw [h0, zero_add]
  let p : ι → Prop := fun i => i ≠ i₀
  refine Finset.sum_nbij' (fun t => t.subtype p) (fun u => u.map (Function.Embedding.subtype p))
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    rw [Finset.mem_powersetCard] at ht1 ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_subtype, Finset.filter_true_of_mem (p := p) fun x hx (h : x = i₀) => ht2 (h ▸ hx),
      ht1.2]
  · intro u hu
    rw [Finset.mem_powersetCard] at hu
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_map]
    refine ⟨⟨Finset.subset_univ _, hu.2⟩, fun h => ?_⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_map.1 h
    exact a.2 ha
  · intro t ht
    obtain ⟨_, ht2⟩ := Finset.mem_filter.1 ht
    exact Finset.subtype_map_of_mem fun x hx h => ht2 (h ▸ hx)
  · intro u _
    ext a
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨b, hb, hba⟩ => (Subtype.ext hba : b = a) ▸ hb, fun h => ⟨a, h, rfl⟩⟩
  · intro t ht
    obtain ⟨_, ht2⟩ := Finset.mem_filter.1 ht
    conv_lhs => rw [← Finset.subtype_map_of_mem (p := p) fun x hx h => ht2 (h ▸ hx)]
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun a _ => resPoly_X_val a

/-- **Generators.** A subalgebra containing all `e_k` contains all symmetric polynomials. -/
theorem symmetric_le_of_esymm_mem (S : Subalgebra ℚ (MvPolynomial ι ℚ))
    (h : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → esymm ι ℚ k ∈ S) {p : MvPolynomial ι ℚ}
    (hp : p.IsSymmetric) : p ∈ S := by
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective ℚ (n := Fintype.card ι) le_rfl ⟨p, hp⟩
  have hq' : p = aeval (fun i : Fin (Fintype.card ι) => esymm ι ℚ (i + 1)) q := by
    have := congrArg Subtype.val hq
    rw [esymmAlgHom_apply] at this
    exact this.symm
  rw [hq']
  have key := Subalgebra.mvPolynomial_aeval_coe S
    (fun i : Fin (Fintype.card ι) => (⟨esymm ι ℚ (i + 1), h _ (by omega) (by omega)⟩ : S)) q
  have key' : (aeval fun i : Fin (Fintype.card ι) => esymm ι ℚ (i + 1)) q =
      ((aeval fun i : Fin (Fintype.card ι) =>
        (⟨esymm ι ℚ (i + 1), h _ (by omega) (by omega)⟩ : S)) q : MvPolynomial ι ℚ) := key
  rw [key']
  exact SetLike.coe_mem _

end StableAdams.ConnectiveComplexKTheory
