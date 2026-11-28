module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.DegreeHomotopyInvariance
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The clutching degree is additive under tensor products

* `sum_pair`: a finite sum over pair codes `< K` supported on `pair a b`, `a, b < N`, is the double sum;
* `kronV u v`: the Kronecker vector in the pair coding; **`Sec.tens`**: Kronecker sections of `f ⊗ g`
  (`kron_fix`, `dot_kronV`: `⟨u ⊗ v, u' ⊗ v'⟩ = ⟨u, u'⟩ ⟨v, v'⟩`);
* **`hasDeg_tens`**, **`degL_mul`**: `deg (L ⊗ L') = deg L + deg L'`;
* `degL_congr`: equal line classes have the same degree.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1

open ProjectionFamilyClassifyingMap Hopf Wind

/-! ### Sums over pair codes -/

theorem sum_pair {K N : ℕ} (hK : N * N ≤ K) (F : ℕ → ℂ)
    (hF : ∀ j, ¬ ((Nat.unpair j).1 < N ∧ (Nat.unpair j).2 < N) → F j = 0) :
    ∑ j : Fin K, F j = ∑ a : Fin N, ∑ b : Fin N, F (Nat.pair a b) := by
  rw [Fin.sum_univ_eq_sum_range F K]
  have hinj : Set.InjOn (fun p : Fin N × Fin N => Nat.pair p.1 p.2) (Finset.univ : Finset (Fin N × Fin N)) :=
    fun p _ q _ h => by
      have := Nat.pair_eq_pair.1 h
      exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  have e1 : (∑ a : Fin N, ∑ b : Fin N, F (Nat.pair a b)) = ∑ p : Fin N × Fin N, F (Nat.pair p.1 p.2) :=
    (Fintype.sum_prod_type' (fun (a : Fin N) (b : Fin N) => F (Nat.pair a b))).symm
  have e2 : (∑ p : Fin N × Fin N, F (Nat.pair p.1 p.2)) =
      ∑ j ∈ (Finset.univ : Finset (Fin N × Fin N)).image (fun p : Fin N × Fin N => Nat.pair (p.1 : ℕ) p.2), F j :=
    (Finset.sum_image (f := F) hinj).symm
  rw [e1, e2]
  symm
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hj
    have := pair_lt_sq (K := N) p.1.2 p.2.2
    exact Finset.mem_range.2 (by omega)
  · refine hF j fun h => hj (Finset.mem_image.2 ⟨(⟨_, h.1⟩, ⟨_, h.2⟩), Finset.mem_univ _, ?_⟩)
    simp [Nat.pair_unpair]

/-! ### Kronecker sections -/

/-- The Kronecker vector in the pair coding. -/
def kronV {N : ℕ} (u v : Fin N → ℂ) (j : ℕ) : ℂ :=
  if h : (Nat.unpair j).1 < N ∧ (Nat.unpair j).2 < N then u ⟨_, h.1⟩ * v ⟨_, h.2⟩ else 0

theorem kronV_pair {N : ℕ} (u v : Fin N → ℂ) (a b : Fin N) : kronV u v (Nat.pair a b) = u a * v b := by
  simp [kronV, Nat.unpair_pair, a.2, b.2]

theorem dot_kronV {N K : ℕ} (hK : N * N ≤ K) (u v u' v' : Fin N → ℂ) :
    star (fun j : Fin K => kronV u v j) ⬝ᵥ (fun j : Fin K => kronV u' v' j) =
      (star u ⬝ᵥ u') * (star v ⬝ᵥ v') := by
  simp only [dotProduct, Pi.star_apply]
  rw [sum_pair hK (fun j => star (kronV u v j) * kronV u' v' j) (fun j hj => by simp [kronV, dite_eq_right hj])]
  simp only [kronV_pair, star_mul', Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem kron_fix {f g : C(X, MS)} {N K : ℕ} (hK : N * N ≤ K) (hf : Good f N) (hg : Good g N) (x : X)
    {u v : Fin N → ℂ} (hu : matF f N x *ᵥ u = u) (hv : matF g N x *ᵥ v = v) :
    matF (tensS f g) K x *ᵥ (fun j : Fin K => kronV u v j) = fun j : Fin K => kronV u v j := by
  funext i
  simp only [mulVec, dotProduct, matF, Matrix.of_apply]
  change ∑ j : Fin K, tensZ (f x).2.1 (g x).2.1 i j * kronV u v j = kronV u v i
  rw [sum_pair hK (fun j => tensZ (f x).2.1 (g x).2.1 i j * kronV u v j)
    (fun j hj => by simp [kronV, dite_eq_right hj])]
  simp only [tensZ, Nat.unpair_pair, kronV_pair]
  have e : ∀ a b : Fin N, (f x).2.1 (Nat.unpair i).1 a * (g x).2.1 (Nat.unpair i).2 b * (u a * v b) =
      ((f x).2.1 (Nat.unpair i).1 a * u a) * ((g x).2.1 (Nat.unpair i).2 b * v b) := fun a b => by ring
  simp_rw [e]
  rw [← Finset.sum_mul_sum]
  by_cases h : (Nat.unpair i).1 < N ∧ (Nat.unpair i).2 < N
  · have h1 := congrFun hu ⟨_, h.1⟩
    have h2 := congrFun hv ⟨_, h.2⟩
    simp only [mulVec, dotProduct, matF, Matrix.of_apply] at h1 h2
    rw [h1, h2, kronV, dite_eq_left h]
  · rw [kronV, dite_eq_right h]
    rcases not_and_or.1 h with h' | h'
    · have h0 : (∑ a : Fin N, (f x).2.1 (Nat.unpair i).1 a * u a) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [good_entry_zero hf x (Or.inl (by omega)), zero_mul]
      rw [h0, zero_mul]
    · have h0 : (∑ b : Fin N, (g x).2.1 (Nat.unpair i).2 b * v b) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [good_entry_zero hg x (Or.inl (by omega)), zero_mul]
      rw [h0, mul_zero]

theorem kronV_ne {N : ℕ} {u v : Fin N → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) {K : ℕ} (hK : N * N ≤ K) :
    (fun j : Fin K => kronV u v j) ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hu
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
  intro h0
  have hlt : Nat.pair a b < K := by have := pair_lt_sq (K := N) a.2 b.2; omega
  have := congrFun h0 ⟨_, hlt⟩
  simp only [Pi.zero_apply, kronV_pair] at this
  exact mul_ne_zero ha hb this

/-- **Kronecker sections of a tensor product.** -/
def Sec.tens {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {f g : C(X, MS)} (φ : C(Y, X)) {N K : ℕ} (hK : N * N ≤ K)
    (hG : Good ((tensS f g).comp φ) K) (a : Sec (f.comp φ) N) (b : Sec (g.comp φ) N) :
    Sec ((tensS f g).comp φ) K where
  good := hG
  s y := fun j => kronV (a.s y) (b.s y) j
  cont := continuous_pi fun j => by
    unfold kronV
    split_ifs
    · exact ((continuous_apply _).comp a.cont).mul ((continuous_apply _).comp b.cont)
    · exact continuous_const
  fix y := by
    have := kron_fix (f := f.comp φ) (g := g.comp φ) hK a.good b.good y (a.fix y) (b.fix y)
    exact this
  ne y := kronV_ne (a.ne y) (b.ne y) hK

/-! ### Additivity of the degree -/

theorem tens1 {f g : C(Grass 1 2, MS)} (hf1 : ∀ x, (f x).1 = 1) (hg1 : ∀ x, (g x).1 = 1) :
    ∀ x, (tensS f g x).1 = 1 := fun x => by
  change (f x).1 * (g x).1 = 1
  rw [hf1, hg1]

/-- **The degree of a tensor product.** -/
theorem hasDeg_tens {f g : C(Grass 1 2, MS)} (hf1 : ∀ x, (f x).1 = 1) (hg1 : ∀ x, (g x).1 = 1) {n m : ℤ}
    (hn : HasDeg f hf1 n) (hm : HasDeg g hg1 m) : HasDeg (tensS f g) (tens1 hf1 hg1) (n + m) := by
  obtain ⟨N₁, a0, a1, ha⟩ := hn
  obtain ⟨N₂, b0, b1, hb⟩ := hm
  let N := max N₁ N₂
  obtain ⟨K₀, hK₀⟩ := exists_good (tensS f g)
  let K := max K₀ (N * N)
  have hGK : Good (tensS f g) K := good_mono hK₀ (le_max_left _ _)
  have hNK : N * N ≤ K := le_max_right _ _
  let a0' := a0.raise (le_max_left N₁ N₂)
  let a1' := a1.raise (le_max_left N₁ N₂)
  let b0' := b0.raise (le_max_right N₁ N₂)
  let b1' := b1.raise (le_max_right N₁ N₂)
  have ha' : IsWind (trL hf1 a0' a1') n := by rw [trL_raise]; exact ha
  have hb' : IsWind (trL hg1 b0' b1') m := by rw [trL_raise]; exact hb
  refine ⟨K, Sec.tens c0 hNK (good_comp hGK c0) a0' b0', Sec.tens c1 hNK (good_comp hGK c1) a1' b1', ?_⟩
  have e : trL (tens1 hf1 hg1) (Sec.tens c0 hNK (good_comp hGK c0) a0' b0') (Sec.tens c1 hNK (good_comp hGK c1) a1' b1') =
      mulP (trL hf1 a0' a1') (trL hg1 b0' b1') :=
    ContinuousMap.ext fun t => Subtype.ext (dot_kronV hNK _ _ _ _)
  rw [e]
  exact isWind_mul ha' hb'

/-- **`deg (L ⊗ L') = deg L + deg L'`.** -/
theorem degL_mul {L L' : VectS (Grass 1 2)} (hL : IsLine L) (hL' : IsLine L') :
    degL (L * L') (isLine_mul hL hL') = degL L hL + degL L' hL' := by
  induction L using Quotient.inductionOn with | h f => ?_
  induction L' using Quotient.inductionOn with | h g => ?_
  exact hasDeg_unique (tens1 hL hL') (hasDeg_of_mk (tensS f g) (tens1 hL hL'))
    (hasDeg_tens hL hL' (hasDeg_of_mk f hL) (hasDeg_of_mk g hL'))

/-! ### Equal line classes -/

theorem degL_congr {L L' : VectS (Grass 1 2)} (hL : IsLine L) (hL' : IsLine L') (h : L = L') :
    degL L hL = degL L' hL' := by subst h; rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1
