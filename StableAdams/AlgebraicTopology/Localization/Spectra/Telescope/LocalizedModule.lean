module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The algebra of the prime-to-`p` telescope


* `tm p k = ordCompl[p]((k+1)!)`, prime to `p` (**`tm_coprime`**), divisible by every `s ≤ k + 1` prime to `p`
  (**`dvd_tm`**); `NN p k j = ∏_{k ≤ i < j} tm p i`;
* for an `ℕ`-diagram `A` of abelian groups whose stages are identified with one group `M` (`e k : M ≃+ A k`) so that
  each transition is multiplication by `tm p k` (**`he`**), and a cocone `ℓ` on `A` which is jointly surjective and
  identifies only classes that agree at a later stage (the two properties of `stable_surj`,
  `stable_eventually`):
  **`tel_smul_bijective`**: every positive integer prime to `p` acts bijectively on the cocone point;
  **`tel_isLocalizedModule`**: `ℓ 0 ∘ e 0 : M → C` is the localization at `(p)`, i.e.
  `IsLocalizedModule (Ideal.span {(p : ℤ)}).primeCompl`.
-/

open CategoryTheory

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.TelAlg

set_option linter.unusedSectionVars false

variable (p : ℕ) [hp : Fact p.Prime]

/-- The telescope multiplier `ordCompl[p]((k+1)!)`. -/
def tm (k : ℕ) : ℕ := ordCompl[p] ((k + 1).factorial)

theorem tm_pos (k : ℕ) : 0 < tm p k := Nat.ordCompl_pos p (Nat.factorial_ne_zero _)

theorem tm_coprime (k : ℕ) : Nat.Coprime (tm p k) p :=
  (Nat.coprime_ordCompl hp.out (Nat.factorial_ne_zero _)).symm

theorem dvd_tm {s : ℕ} (hs : 0 < s) (hsp : Nat.Coprime s p) {k : ℕ} (hk : s ≤ k + 1) : s ∣ tm p k :=
  Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_factorial hs hk)
    (fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hsp.symm h)

/-- `∏_{k ≤ i < j} tm p i`. -/
def NN (k j : ℕ) : ℕ := ∏ i ∈ Finset.Ico k j, tm p i

theorem NN_self (k : ℕ) : NN p k k = 1 := by simp [NN]

theorem NN_succ {k j : ℕ} (h : k ≤ j) : NN p k (j + 1) = NN p k j * tm p j := by
  unfold NN; rw [Finset.prod_Ico_succ_top h]

theorem NN_coprime (k j : ℕ) : Nat.Coprime (NN p k j) p :=
  Nat.Coprime.prod_left fun i _ => tm_coprime p i

theorem dvd_NN {s : ℕ} (hs : 0 < s) (hsp : Nat.Coprime s p) (k : ℕ) : s ∣ NN p k (k + s) := by
  have hmem : k + s - 1 ∈ Finset.Ico k (k + s) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
  exact (dvd_tm p hs hsp (k := k + s - 1) (by omega)).trans (Finset.dvd_prod_of_mem _ hmem)

theorem mem_primeCompl_of_coprime {n : ℕ} (h : Nat.Coprime n p) :
    (n : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
  change (n : ℤ) ∉ Ideal.span {(p : ℤ)}
  rw [Ideal.mem_span_singleton]
  intro hd
  have h' : p ∣ n := by exact_mod_cast hd
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 h.symm h'

section Tel

variable {M : Type*} [AddCommGroup M] (A : ℕ ⥤ AddCommGrpCat.{0}) (e : ∀ k, M ≃+ A.obj k)
  (he : ∀ (k : ℕ) (x : M), A.map (homOfLE (Nat.le_succ k)) (e k x) = e (k + 1) (tm p k • x))
  {C : AddCommGrpCat.{0}} (ℓ : ∀ k, A.obj k ⟶ C)
  (hℓ : ∀ (k j : ℕ) (a : k ⟶ j) (x : A.obj k), ℓ j (A.map a x) = ℓ k x)
  (hsurj : ∀ y : C, ∃ (k : ℕ) (x : A.obj k), ℓ k x = y)
  (hev : ∀ (k : ℕ) (x x' : A.obj k), ℓ k x = ℓ k x' → ∃ (j : ℕ) (a : k ⟶ j), A.map a x = A.map a x')

include he in
theorem map_e {k j : ℕ} (a : k ⟶ j) (x : M) : A.map a (e k x) = e j (NN p k j • x) := by
  have hkj : k ≤ j := leOfHom a
  induction j, hkj using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim a (𝟙 k), A.map_id, NN_self, one_smul]
    rfl
  | succ j hkj ih =>
    rw [Subsingleton.elim a (homOfLE hkj ≫ homOfLE (Nat.le_succ j)), A.map_comp,
      ConcreteCategory.comp_apply, ih (homOfLE hkj), he, NN_succ p hkj, mul_comm, mul_smul]

include he hℓ in
theorem ℓ_smul {k j : ℕ} (a : k ⟶ j) (x : M) : ℓ k (e k x) = ℓ j (e j (NN p k j • x)) := by
  rw [← map_e p A e he a, hℓ]

include he hℓ hsurj hev in
/-- **Every positive integer prime to `p` acts bijectively on the telescope colimit.** -/
theorem tel_smul_bijective (s : ℕ) (hs : 0 < s) (hsp : Nat.Coprime s p) :
    Function.Bijective (fun y : C => s • y) := by
  constructor
  · intro y y' hyy
    obtain ⟨k, x, rfl⟩ := hsurj y
    obtain ⟨k', x', rfl⟩ := hsurj y'
    obtain ⟨m, x, rfl⟩ := (e k).surjective x
    obtain ⟨m', x', rfl⟩ := (e k').surjective x'
    let K := max k k'
    rw [ℓ_smul p A e he ℓ hℓ (homOfLE (le_max_left k k')),
      ℓ_smul p A e he ℓ hℓ (homOfLE (le_max_right k k'))] at hyy ⊢
    generalize NN p k K • m = u at hyy ⊢
    generalize NN p k' K • m' = u' at hyy ⊢
    simp only at hyy
    rw [← map_nsmul, ← map_nsmul, ← map_nsmul, ← map_nsmul] at hyy
    obtain ⟨j, a, ha⟩ := hev K _ _ hyy
    rw [map_e p A e he a, map_e p A e he a] at ha
    have h1 : NN p K j • s • u = NN p K j • s • u' := (e j).injective ha
    rw [ℓ_smul p A e he ℓ hℓ a, ℓ_smul p A e he ℓ hℓ a]
    obtain ⟨c, hc⟩ := dvd_NN p hs hsp j
    rw [ℓ_smul p A e he ℓ hℓ (homOfLE (Nat.le_add_right j s)),
      ℓ_smul p A e he ℓ hℓ (homOfLE (Nat.le_add_right j s)), hc]
    congr 2
    have h2 : (NN p K j * s) • u = (NN p K j * s) • u' := by rwa [mul_smul, mul_smul]
    have h3 : (s * c * NN p K j) • u = (s * c * NN p K j) • u' := by
      rw [show s * c * NN p K j = c * (NN p K j * s) by ring, mul_smul c, mul_smul c, h2]
    rw [← mul_smul, ← mul_smul]
    exact h3
  · intro y
    obtain ⟨k, x, rfl⟩ := hsurj y
    obtain ⟨m, rfl⟩ := (e k).surjective x
    obtain ⟨c, hc⟩ := dvd_NN p hs hsp k
    refine ⟨ℓ (k + s) (e (k + s) (c • m)), ?_⟩
    simp only
    rw [ℓ_smul p A e he ℓ hℓ (homOfLE (Nat.le_add_right k s)), hc, ← map_nsmul, ← map_nsmul, mul_smul]

include he hℓ hsurj hev in
/-- **The telescope colimit is the localization of `M` at `(p)`.** -/
theorem tel_isLocalizedModule :
    IsLocalizedModule (Ideal.span {(p : ℤ)}).primeCompl
      ((ℓ 0).hom.toIntLinearMap.comp (e 0).toAddMonoidHom.toIntLinearMap) where
  map_units := by
    rintro ⟨s, hs⟩
    rw [Module.End.isUnit_iff]
    have hs' : ¬ (p : ℤ) ∣ s := fun hd => hs (Ideal.mem_span_singleton.2 hd)
    have hn : 0 < s.natAbs := Int.natAbs_pos.2 (fun h0 => hs' (h0 ▸ dvd_zero _))
    have hcop : Nat.Coprime s.natAbs p := by
      refine (Nat.Prime.coprime_iff_not_dvd hp.out).2 (fun hd => hs' ?_) |>.symm
      exact Int.natCast_dvd.2 hd
    have hb := tel_smul_bijective p A e he ℓ hℓ hsurj hev s.natAbs hn hcop
    have key : (algebraMap ℤ (Module.End ℤ C) s : C → C) =
        if 0 ≤ s then (fun y => s.natAbs • y) else (fun y => -(s.natAbs • y)) := by
      funext y
      change s • y = _
      split_ifs with h
      · show s • y = s.natAbs • y
        rw [← natCast_zsmul, Int.natAbs_of_nonneg h]
      · show s • y = -(s.natAbs • y)
        rw [← natCast_zsmul, Int.ofNat_natAbs_of_nonpos (by omega), neg_zsmul, neg_neg]
    rw [key]
    split_ifs
    · exact hb
    · exact neg_bijective.comp hb
  surj := by
    intro y
    obtain ⟨k, x, rfl⟩ := hsurj y
    obtain ⟨m, rfl⟩ := (e k).surjective x
    refine ⟨(m, ⟨(NN p 0 k : ℤ), mem_primeCompl_of_coprime p (NN_coprime p 0 k)⟩), ?_⟩
    change ((NN p 0 k : ℤ)) • ℓ k (e k m) = ℓ 0 (e 0 m)
    rw [ℓ_smul p A e he ℓ hℓ (homOfLE (Nat.zero_le k)) m, natCast_zsmul, ← map_nsmul, ← map_nsmul]
  exists_of_eq := by
    intro x x' h
    change ℓ 0 (e 0 x) = ℓ 0 (e 0 x') at h
    obtain ⟨j, a, ha⟩ := hev 0 _ _ h
    rw [map_e p A e he a, map_e p A e he a] at ha
    refine ⟨⟨(NN p 0 j : ℤ), mem_primeCompl_of_coprime p (NN_coprime p 0 j)⟩, ?_⟩
    change (NN p 0 j : ℤ) • x = (NN p 0 j : ℤ) • x'
    rw [natCast_zsmul, natCast_zsmul]
    exact (e j).injective ha

end Tel

end StableAdams.AlgebraicPermutativeCategories.RankLocal.TelAlg
