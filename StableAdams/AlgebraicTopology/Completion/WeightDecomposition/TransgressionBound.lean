module

public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.EigenvalueTwoRank
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.SecondPage
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.SecondPageAxes
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.PageEdgeMaps
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.PageAnnihilator
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The weight-one transgression bound

Let `φ : A ⟶ B` be a degreewise surjection of simplicial modules over a field of characteristic
zero, with connected base `B`, connected kernel `K` and acyclic total space (`H_m(U A) = 0`,
`m > 0`). **`rank_eig2_transgression`**: for `k ≥ 2`,

`rank eig₂(ψ², H_k(U B)) ≤ rank eig₂(ψ², H_{k-1}(U K))`.

The weight-one classes of the bottom row survive to page `k` (all intermediate differentials land
off the axes, where there is no weight one: `noTwo_psiF`); there the transgression is injective
because `E^{k+1}_{k,k} = E^∞_{k,k} = 0`; and the eigenvalue-`2` part of the left column only shrinks
from page to page, `2` being a simple root of an annihilating polynomial (`aeval_left_eq_zero`).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite Polynomial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights StableAdams.ArithmeticFractureSquare.FieldDuality

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Generic page steps -/

section Generic

variable {R : Type u} [Field R] {Cc : ChainComplex (ModuleCat.{u} R) ℕ} {Fl : Filtration Cc}
  (Φ : FilteredHom Fl Fl)

lemma rank_eig2_congr {r : ℕ} {a a' : ℤ} {n n' : ℕ} (ha : a = a') (hn : n = n') :
    Module.rank R (eig2 (Φ.Emap r a n)) = Module.rank R (eig2 (Φ.Emap r a' n')) := by
  subst ha hn; rfl

lemma noTwo_congr {r : ℕ} {a a' : ℤ} {n n' : ℕ} (ha : a = a') (hn : n = n')
    (h : NoTwo (Φ.Emap r a n)) : NoTwo (Φ.Emap r a' n') := by
  subst ha hn; exact h

lemma aeval_congr {r : ℕ} {a a' : ℤ} {n n' : ℕ} (ha : a = a') (hn : n = n') (p : R[X])
    (h : aeval (Φ.Emap r a n) p = 0) : aeval (Φ.Emap r a' n') p = 0 := by
  subst ha hn; exact h

lemma dr_intertwine (r : ℕ) (a : ℤ) (n : ℕ) (e : E Fl r a n) :
    dr Fl r a n (Φ.Emap r a n e) = Φ.Emap r (a - (r + 1)) (n - 1) (dr Fl r a n e) :=
  (LinearMap.congr_fun (Φ.Emap_dr r a n) e).symm

/-- `d^{r+1}` kills `eig₂` when its target has no weight one. -/
lemma dr_eig2_eq_zero (r : ℕ) (a : ℤ) (n : ℕ) (h : NoTwo (Φ.Emap r (a - (r + 1)) (n - 1)))
    (y : E Fl r a n) (hy : y ∈ eig2 (Φ.Emap r a n)) : dr Fl r a n y = 0 := by
  refine h.eq_zero_of_eigen ?_
  rw [← dr_intertwine, mem_eig2.mp hy, map_smul]

/-- **Bottom step**: `rank eig₂(E^{r+1}) ≤ rank eig₂(E^{r+2})` at a position where `d^{r+1}` kills
`eig₂` and no differential enters. -/
lemma rank_bottom_step (r : ℕ) (a : ℤ) (m : ℕ) (hBd : Bd Fl (r + 1) a (m + 1) ≤ Bd Fl r a (m + 1))
    (hkill : ∀ y ∈ eig2 (Φ.Emap r a (m + 1)), dr Fl r a (m + 1) y = 0) :
    Module.rank R (eig2 (Φ.Emap r a (m + 1))) ≤
      Module.rank R (eig2 (Φ.Emap (r + 1) a (m + 1))) := by
  refine rank_eig2_le_of_surj_on (botMap r a (m + 1) hBd) (botMap_intertwine Φ r a (m + 1) hBd)
    fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := exists_lift_of_dr r a m y (hkill y hy)
  refine ⟨mkE Fl x hx, ?_, hxy⟩
  rw [mem_eig2]
  apply botMap_injective r a (m + 1) hBd
  rw [botMap_intertwine, map_smul, botMap_mkE, hxy, mem_eig2.mp hy]

/-- **The transgression is injective** when the next page vanishes. -/
lemma dr_injective_of_vanish (r : ℕ) (a : ℤ) (m : ℕ)
    (hBd : Bd Fl (r + 1) a (m + 1) ≤ Bd Fl r a (m + 1))
    (hz : ∀ e : E Fl (r + 1) a (m + 1), e = 0) : Function.Injective (dr Fl r a (m + 1)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨x, hx, hxy⟩ := exists_lift_of_dr r a m y hy
  rw [← hxy, ← botMap_mkE r a (m + 1) hBd x hx, hz (mkE Fl x hx), map_zero]

/-- **Left step**: the left column `eig₂` only shrinks. -/
lemma rank_left_step (hF : FirstQuadrant Fl) (r n : ℕ) (S : R[X]) (hS : S.eval 2 ≠ 0)
    (hann : aeval (Φ.Emap r 0 n) ((X - C 2) * S) = 0) :
    Module.rank R (eig2 (Φ.Emap (r + 1) 0 n)) ≤ Module.rank R (eig2 (Φ.Emap r 0 n)) :=
  rank_eig2_le_of_surjective (leftMap hF r n) (leftMap_intertwine Φ hF r n)
    (leftMap_surjective hF r n) S hS hann

end Generic

/-! ### The linear fibration -/

section Main

variable {R : Type u} [Field R] [CharZero R] {A B : SimplicialObject (ModuleCat.{u} R)}
  (φ : A ⟶ B) [Fibration (Umap φ)] (hφ : ∀ n, Function.Surjective (φ.app n).hom)
  (hK : Subsingleton ((moore (kerObj φ)).homology 0))
  (hB : Subsingleton ((moore B).homology 0))
  (hA : ∀ m, 0 < m → Subsingleton (NH R m (UM A)))

omit [CharZero R] [Fibration (Umap φ)] in
include hA in
/-- Pages above the diagonal vanish when the total space is acyclic. -/
lemma E_vanish_of_acyclic (r : ℕ) (k : ℕ) (hk : 0 < k) (hr : k ≤ r) (hrk : k + 1 ≤ k + r)
    (e : E (baseFiltration (Umap φ) R) r (k : ℤ) k) : e = 0 := by
  have hc := convergenceEquiv (baseFiltration (Umap φ) R) (baseFiltration_firstQuadrant (Umap φ) R) r (k : ℤ) k
    (by exact_mod_cast hr) (by omega)
  have hsub : Subsingleton (Hc ((UM A).normalizedChainComplex (ModuleCat.of R R)) k) := by
    have := hA k hk
    exact (hcEquivHomology _ k).toEquiv.subsingleton
  have : Subsingleton (SubQuot (FH (baseFiltration (Umap φ) R) (k : ℤ) k)
      (FH (baseFiltration (Umap φ) R) ((k : ℤ) - 1) k)) := by
    infer_instance
  exact hc.injective (Subsingleton.elim _ _)

include hφ hK hB in
/-- The bottom row survives to page `k`. -/
lemma rank_bottom_chain (m : ℕ) (hm : 1 ≤ m) :
    ∀ r, 1 ≤ r → r ≤ m → Module.rank R (eig2 ((psiF φ).Emap 1 ((m + 1 : ℕ) : ℤ) (m + 1))) ≤
      Module.rank R (eig2 ((psiF φ).Emap r ((m + 1 : ℕ) : ℤ) (m + 1))) := by
  intro r hr1 hrm
  induction r, hr1 using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    refine (ih (by omega)).trans ?_
    refine rank_bottom_step (psiF φ) r _ m
      (Bd_succ_le_of_top (baseFiltration_firstQuadrant (Umap φ) R) r _ (m + 1) (by push_cast; omega))
      fun y hy => dr_eig2_eq_zero (psiF φ) r _ (m + 1) ?_ y hy
    have hno := noTwo_psiF φ hφ hK hB r hr (m - r) r (by omega) (by omega)
    exact noTwo_congr (psiF φ) (by push_cast; omega) (by omega) hno

include hφ hK hB in
/-- The left column only shrinks from page `2` on. -/
lemma rank_left_chain (b : ℕ) (hb : 0 < b) :
    ∀ r, 1 ≤ r → Module.rank R (eig2 ((psiF φ).Emap r 0 (0 + b))) ≤
      Module.rank R (eig2 ((psiF φ).Emap 1 0 (0 + b))) := by
  obtain ⟨S, hS, hann⟩ := aeval_left_eq_zero φ hφ hK hB b hb
  have hann1 := aeval_congr (psiF φ) (Nat.cast_zero (R := ℤ)) rfl _ hann
  intro r hr1
  induction r, hr1 using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    exact (rank_left_step (psiF φ) (baseFiltration_firstQuadrant (Umap φ) R) r _ S hS
      (aeval_Emap_eq_zero_of_le (psiF φ) hr _ _ _ hann1)).trans ih

include hφ hK hB hA in
/-- **The weight-one transgression bound.** -/
theorem rank_eig2_transgression (k : ℕ) (hk : 2 ≤ k) :
    Module.rank R (eig2 (psiEnd B k 2)) ≤ Module.rank R (eig2 (psiEnd (kerObj φ) (k - 1) 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hBd := Bd_succ_le_of_top (baseFiltration_firstQuadrant (Umap φ) R) m
    ((m + 1 : ℕ) : ℤ) (m + 1) (by push_cast; omega)
  have hinj := dr_injective_of_vanish (Fl := baseFiltration (Umap φ) R) m ((m + 1 : ℕ) : ℤ) m hBd
    (E_vanish_of_acyclic φ hA (m + 1) (m + 1) (by omega) (by omega) (by omega))
  calc Module.rank R (eig2 (psiEnd B (m + 1) 2))
      = Module.rank R (eig2 ((psiF φ).Emap 1 ((m + 1 : ℕ) : ℤ) (m + 1 + 0))) :=
        rank_eig2_bottom φ hφ hK (m + 1)
    _ ≤ Module.rank R (eig2 ((psiF φ).Emap m ((m + 1 : ℕ) : ℤ) (m + 1))) :=
        rank_bottom_chain φ hφ hK hB m hm m hm le_rfl
    _ ≤ Module.rank R (eig2 ((psiF φ).Emap m (((m + 1 : ℕ) : ℤ) - (m + 1)) (m + 1 - 1))) :=
        rank_eig2_le_of_injective _ (dr_intertwine (psiF φ) m _ (m + 1)) hinj
    _ = Module.rank R (eig2 ((psiF φ).Emap m 0 (0 + m))) :=
        rank_eig2_congr (psiF φ) (by push_cast; ring) (by omega)
    _ ≤ Module.rank R (eig2 ((psiF φ).Emap 1 0 (0 + m))) :=
        rank_left_chain φ hφ hK hB m (by omega) m hm
    _ = Module.rank R (eig2 ((psiF φ).Emap 1 ((0 : ℕ) : ℤ) (0 + m))) :=
        rank_eig2_congr (psiF φ) (Nat.cast_zero (R := ℤ)).symm rfl
    _ = Module.rank R (eig2 (psiEnd (kerObj φ) (m + 1 - 1) 2)) :=
        rank_eig2_left φ hφ hK hB m

end Main

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
