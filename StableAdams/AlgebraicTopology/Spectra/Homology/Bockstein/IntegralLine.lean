module

public import StableAdams.AlgebraicTopology.Spectra.Homology.Bockstein.LongExactSequence
public import StableAdams.RingTheory.Localization.Int.AtPrimeCyclicLifting
public import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral homology line from a mod-`p` line
-/

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.ArithmeticFractureSquare.PLocal

variable (p : ℕ) [Fact p.Prime]

theorem mem_pI_smul_top {M : Type} [AddCommGroup M] [Module (R p) M] (x : M) :
    x ∈ pI p • (⊤ : Submodule (R p) M) ↔ ∃ y, pR p • y = x := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- A finitely generated `R`-module with `M = pM` vanishes (the Nakayama step). -/
theorem subsingleton_of_p_div {M : Type} [AddCommGroup M] [Module (R p) M] [Module.Finite (R p) M]
    (h : ∀ x : M, ∃ y, pR p • y = x) : Subsingleton M := by
  have ht : pI p • (⊤ : Submodule (R p) M) = ⊤ :=
    eq_top_iff.mpr fun x _ => (mem_pI_smul_top p x).mpr (h x)
  have hb := eq_bot_of_quotient_trivial p ht
  exact ⟨fun a b => by
    have ha : a ∈ (⊥ : Submodule (R p) M) := hb ▸ Submodule.mem_top
    have hb' : b ∈ (⊥ : Submodule (R p) M) := hb ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb'
    rw [ha, hb']⟩

theorem exists_int_sub_mem (a : R p) : ∃ (n : ℤ) (c : R p), a = algebraMap ℤ (R p) n + c * pR p := by
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (residueEquiv p (Ideal.Quotient.mk _ a))
  have h : Ideal.Quotient.mk (Ideal.span {pR p}) a = Ideal.Quotient.mk _ (algebraMap ℤ (R p) n) :=
    (residueEquiv p).injective (by rw [residueEquiv_algebraMap, hn])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h)
  exact ⟨n, c, by rw [hc]; ring⟩

/-- An additive map killing `pM` into an `R`-module killed by `p` is `R`-linear. -/
theorem map_smul_of_p {M N : Type} [AddCommGroup M] [Module (R p) M] [AddCommGroup N] [Module (R p) N]
    (f : M →+ N) (hf : ∀ y, f (pR p • y) = 0) (hN : ∀ z : N, pR p • z = 0) (a : R p) (x : M) :
    f (a • x) = a • f x := by
  obtain ⟨n, c, rfl⟩ := exists_int_sub_mem p a
  have e1 : (c * pR p) • x = pR p • (c • x) := by rw [mul_comm, mul_smul]
  have e2 : (c * pR p) • f x = c • (pR p • f x) := by rw [mul_smul]
  have e3 : algebraMap ℤ (R p) n = (n : R p) := by simp
  rw [add_smul, add_smul, map_add, e1, hf, e2, hN, smul_zero, add_zero, add_zero, e3,
    Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

/-- **Cyclic lifting, in exact-sequence form.** If `f : M ⟶ N` is surjective with kernel exactly `pM`, `N` is a
copy of `ZMod p`, and `p` is injective on the finitely generated `M`, then `M ≃ R`. -/
theorem line_of_residue {M N : Type} [AddCommGroup M] [Module (R p) M] [Module.Finite (R p) M]
    [AddCommGroup N] (f : M →+ N) (hs : Function.Surjective f) (hk : ∀ x, f x = 0 ↔ ∃ y, pR p • y = x)
    (eN : N ≃+ ZMod p) (hinj : ∀ z : M, pR p • z = 0 → z = 0) : Nonempty (M ≃ₗ[R p] R p) := by
  let g : M →+ R p ⧸ pI p :=
    ((residueEquiv p).symm.toAddEquiv.toAddMonoidHom.comp eN.toAddMonoidHom).comp f
  have hg0 : ∀ x, g x = 0 ↔ ∃ y, pR p • y = x := fun x => by
    simp only [g, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquivClass.map_eq_zero_iff,
      RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, map_eq_zero_iff _ (RingEquiv.injective _)]
    exact hk x
  have hN : ∀ z : R p ⧸ pI p, pR p • z = 0 := fun z => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have e : pR p • Ideal.Quotient.mk (pI p) b = Ideal.Quotient.mk (pI p) (pR p * b) := rfl
    rw [e, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let φ : M →ₗ[R p] R p ⧸ pI p :=
    { g with map_smul' := map_smul_of_p p g (fun y => (hg0 _).mpr ⟨y, rfl⟩) hN }
  have hφs : Function.Surjective φ := by
    intro z
    obtain ⟨x, hx⟩ := hs (eN.symm ((residueEquiv p) z))
    exact ⟨x, by simp [φ, g, hx]⟩
  have hker : LinearMap.ker φ = pI p • ⊤ := by
    ext x
    rw [LinearMap.mem_ker, mem_pI_smul_top]
    exact hg0 x
  let e : (M ⧸ pI p • (⊤ : Submodule (R p) M)) ≃ₗ[R p] (R p ⧸ pI p) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφs)
  obtain ⟨x, hx⟩ := hφs 1
  have hx0 : Submodule.Quotient.mk (p := pI p • (⊤ : Submodule (R p) M)) x ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, ← hker, LinearMap.mem_ker, hx]
    exact one_ne_zero
  have hpi : Function.Injective fun m : M => pR p • m := fun a b hab => by
    rw [← sub_eq_zero]; apply hinj; simp only at hab; rw [smul_sub, hab, sub_self]
  have hbij := bijective_smul_of_residue p e hpi x hx0
  exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton (R p) M x) hbij).symm⟩


open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.EilenbergMacLaneRingSpectrum

variable (E : SymmetricSpectrum)

theorem bock_zero (i : ℤ) : bock p E i 0 = 0 := (bock_exact_bock p E i 0).mpr ⟨0, map_zero _⟩

/-- **Vanishing off the mod-`p` line**: if `H_i(E; k) = 0` and `H_i(E; R)` is finitely generated, `H_i(E; R) = 0`. -/
theorem subsingleton_H_R (i : ℤ) [Module.Finite (R p) (Spec.H (R p) i E)]
    (hk : Subsingleton (Spec.H (ZMod p) i E)) : Subsingleton (Spec.H (R p) i E) :=
  subsingleton_of_p_div p fun x => by
    obtain ⟨y, hy⟩ := (bock_exact_quot p E i x).mp (Subsingleton.elim _ _)
    exact ⟨y, by rw [pR_eq]; exact hy⟩

/-- **The integral homology line.** From the mod-`p` line (`H_i(E; k) = 0` for `i ≠ d`, `H_d(E; k) ≃ k`) and
degreewise finite generation of `H_*(E; R)`: `H_i(E; R) = 0` for `i ≠ d` and `H_d(E; R) ≃ R`. -/
theorem integral_line (d : ℤ) (hfg : ∀ i, Module.Finite (R p) (Spec.H (R p) i E))
    (hk : ∀ i, i ≠ d → Subsingleton (Spec.H (ZMod p) i E))
    (hkd : Nonempty (Spec.H (ZMod p) d E ≃+ ZMod p)) :
    (∀ i, i ≠ d → Subsingleton (Spec.H (R p) i E)) ∧ Nonempty (Spec.H (R p) d E ≃ₗ[R p] R p) := by
  have h0 : ∀ i, i ≠ d → Subsingleton (Spec.H (R p) i E) := fun i hi =>
    have := hfg i
    subsingleton_H_R p E i (hk i hi)
  refine ⟨h0, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by ring⟩
  have := hfg (j + 1)
  have hj : Subsingleton (Spec.H (R p) j E) := h0 j (by omega)
  have hj2 : Subsingleton (Spec.H (ZMod p) (j + 1 + 1) E) := hk _ (by omega)
  obtain ⟨eN⟩ := hkd
  refine line_of_residue p (Hom.cmap (coefficientQuotient p) (j + 1) E) ?_ ?_ eN ?_
  · intro c
    exact (bock_exact_bock p E j c).mp (Subsingleton.elim _ _)
  · intro x
    rw [bock_exact_quot, pR_eq]
  · intro z hz
    obtain ⟨c, rfl⟩ := (bock_exact_mp p E (j + 1) z).mp (by rw [← pR_eq]; exact hz)
    rw [Subsingleton.elim c 0, bock_zero]

/-- **Uniqueness of the degree.** -/
theorem integral_line_degree_unique (d d' : ℤ) (h : ∀ i, i ≠ d → Subsingleton (Spec.H (R p) i E))
    (h' : Nonempty (Spec.H (R p) d' E ≃ₗ[R p] R p)) : d' = d := by
  by_contra hne
  obtain ⟨e⟩ := h'
  have := h d' hne
  exact one_ne_zero (e.symm.injective (Subsingleton.elim _ _))

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
