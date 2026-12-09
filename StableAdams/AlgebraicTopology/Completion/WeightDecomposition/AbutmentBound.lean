module

public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.EigenvalueTwoFiltration
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.SecondPage
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.SecondPageAxes
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.PageEdgeMaps
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.PageAnnihilator
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.TransgressionBound
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The weight-one abutment bound

For a degreewise surjection `φ : A ⟶ B` of simplicial modules over a field of characteristic zero
with connected base `B` and connected kernel `K`, **`rank_eig2_abutment`**: for `m ≥ 1`,

`rank eig₂(ψ², H_m(U A)) ≤ rank eig₂(ψ², H_m(U B)) + rank eig₂(ψ², H_m(U K))`.

`H_m(U A)` is filtered by the base filtration with graded pieces `E^∞_{a,m}`
(`convergenceEquiv`, intertwining `ψ`: `convergenceEquiv_psi`); `eig₂` is subadditive along the
filtration (`rank_eig2_le_sum_gr`), vanishes on `E^∞_{a,m}` for `0 < a < m` (`noTwo_psiF`), and on
the axes is bounded by the second page (`botMap` injections, `leftMap` surjections).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite Polynomial Finset

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights StableAdams.ArithmeticFractureSquare.FieldDuality

/-! ### The abutment of a filtered endomorphism -/

section Generic

variable {R : Type u} [Field R] {Cc : ChainComplex (ModuleCat.{u} R) ℕ} {Fl : Filtration Cc}
  (Φ : FilteredHom Fl Fl) (m : ℕ)

lemma hcMap_mem_FH (a : ℤ) (h : Hc Cc m) (hh : h ∈ FH Fl a m) : hcMap Φ.φ m h ∈ FH Fl a m := by
  obtain ⟨z, hz, rfl⟩ := hh
  exact ⟨⟨(Φ.φ.f m).hom z.1, chainMap_map_cycle Φ.φ z.2⟩, Φ.mem a m z.1 hz, rfl⟩

lemma rank_eig2_eq_zero_of_noTwo {M : Type u} [AddCommGroup M] [Module R M] {f : Module.End R M}
    (hf : NoTwo f) : Module.rank R (eig2 f) = 0 := by
  have : Subsingleton (eig2 f) := ⟨fun x y => Subtype.ext
    ((hf.eq_zero_of_eigen (mem_eig2.mp x.2)).trans (hf.eq_zero_of_eigen (mem_eig2.mp y.2)).symm)⟩
  exact rank_subsingleton' _ _

variable (hF : FirstQuadrant Fl)

/-- **The convergence isomorphism intertwines `Φ`.** -/
lemma convergenceEquiv_psi (r : ℕ) (a : ℤ) (har : a ≤ r) (hrn : (m : ℤ) + 1 ≤ a + r)
    (e : E Fl r a m) :
    convergenceEquiv Fl hF r a m har hrn (Φ.Emap r a m e) =
      grT (hcMap Φ.φ m) (fun b => FH Fl b m) (hcMap_mem_FH Φ m) a
        (convergenceEquiv Fl hF r a m har hrn e) := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  rfl

include hF in
/-- `eig₂` of `Hc_m` is bounded by the sum over the `E^∞` pages. -/
theorem rank_eig2_Hc_le (r : ℕ) (hr : m + 1 ≤ r) :
    Module.rank R (eig2 (hcMap Φ.φ m)) ≤
      ∑ a ∈ range (m + 1), Module.rank R (eig2 (Φ.Emap r a m)) := by
  have hmono : ∀ b : ℤ, FH Fl (b - 1) m ≤ FH Fl b m := fun b => FH_mono (Fl := Fl) (by omega) m
  have hbot : FH Fl (-1) m = ⊥ := FH_neg hF (by omega) m
  have h := rank_eig2_le_sum_gr (T := hcMap Φ.φ m) (F := fun b => FH Fl b m)
    (hT := hcMap_mem_FH Φ m) hmono hbot m
  have htop : FH Fl (m : ℤ) m = ⊤ := FH_top hF m
  let eT : (FH Fl (m : ℤ) m) ≃ₗ[R] Hc Cc m := (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  have heT : ∀ x, eT (resT (hcMap Φ.φ m) (fun b => FH Fl b m) (hcMap_mem_FH Φ m) m x) =
      hcMap Φ.φ m (eT x) := fun x => rfl
  rw [← rank_eig2_eq_of_equiv eT heT]
  refine h.trans (Finset.sum_le_sum fun a ha => ?_)
  rw [mem_range] at ha
  exact (rank_eig2_eq_of_equiv (convergenceEquiv Fl hF r a m (by omega) (by omega))
    (convergenceEquiv_psi Φ m hF r a (by omega) (by omega))).symm.le

end Generic

/-! ### The linear fibration -/

section Main

variable {R : Type u} [Field R] [CharZero R] {A B : SimplicialObject (ModuleCat.{u} R)}
  (φ : A ⟶ B) [Fibration (Umap φ)] (hφ : ∀ n, Function.Surjective (φ.app n).hom)
  (hK : Subsingleton ((moore (kerObj φ)).homology 0))
  (hB : Subsingleton ((moore B).homology 0))

omit [CharZero R] [Fibration (Umap φ)] in
/-- The bottom-row pages only shrink. -/
lemma rank_bottom_down (k : ℕ) :
    ∀ r, 1 ≤ r → Module.rank R (eig2 ((psiF φ).Emap r (k : ℤ) k)) ≤
      Module.rank R (eig2 ((psiF φ).Emap 1 (k : ℤ) k)) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have hBd := Bd_succ_le_of_top (baseFiltration_firstQuadrant (Umap φ) R) r (k : ℤ) k
      (by push_cast; omega)
    exact (rank_eig2_le_of_injective (botMap r (k : ℤ) k hBd)
      (botMap_intertwine (psiF φ) r (k : ℤ) k hBd) (botMap_injective r (k : ℤ) k hBd)).trans ih

include hφ hK hB in
/-- The `E^∞` term at `(a, m)` is bounded by the axes. -/
lemma rank_Einf_le (m : ℕ) (hm : 0 < m) (a : ℕ) (ha : a ≤ m) :
    Module.rank R (eig2 ((psiF φ).Emap (m + 1) (a : ℤ) m)) ≤
      (if a = 0 then Module.rank R (eig2 (psiEnd (kerObj φ) m 2)) else 0) +
        (if a = m then Module.rank R (eig2 (psiEnd B m 2)) else 0) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
    calc Module.rank R (eig2 ((psiF φ).Emap (m + 1) ((0 : ℕ) : ℤ) m))
        = Module.rank R (eig2 ((psiF φ).Emap (m + 1) 0 (0 + m))) :=
          rank_eig2_congr (psiF φ) Nat.cast_zero (by omega)
      _ ≤ Module.rank R (eig2 ((psiF φ).Emap 1 0 (0 + m))) :=
          rank_left_chain φ hφ hK hB m hm (m + 1) (by omega)
      _ = Module.rank R (eig2 ((psiF φ).Emap 1 ((0 : ℕ) : ℤ) (0 + m))) :=
          rank_eig2_congr (psiF φ) Nat.cast_zero.symm rfl
      _ = _ := rank_eig2_left φ hφ hK hB m
  rcases eq_or_lt_of_le ha with rfl | ham
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true rfl), zero_add]
    exact (rank_bottom_down φ a (a + 1) (by omega)).trans (rank_eig2_bottom φ hφ hK a).symm.le
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
    have hno := noTwo_psiF φ hφ hK hB (m + 1) (by omega) a (m - a) ha0 (by omega)
    rw [rank_eig2_eq_zero_of_noTwo (noTwo_congr (psiF φ) rfl (by omega) hno)]

include hφ hK hB in
/-- **The weight-one abutment bound.** -/
theorem rank_eig2_abutment (m : ℕ) (hm : 0 < m) :
    Module.rank R (eig2 (psiEnd A m 2)) ≤
      Module.rank R (eig2 (psiEnd B m 2)) + Module.rank R (eig2 (psiEnd (kerObj φ) m 2)) := by
  rw [rank_eig2_eq_of_equiv (normHc A m) (normHc_psi A m)]
  refine (rank_eig2_Hc_le (psiF φ) m (baseFiltration_firstQuadrant (Umap φ) R) (m + 1) le_rfl).trans ?_
  refine (Finset.sum_le_sum fun a ha => rank_Einf_le φ hφ hK hB m hm a
    (Nat.lt_succ_iff.mp (mem_range.mp ha))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range (m + 1)) 0, Finset.sum_ite_eq' (range (m + 1)) m,
    ite_eq_left_of_eq_true _ _ (eq_true (mem_range.mpr (by omega))), ite_eq_left_of_eq_true _ _ (eq_true (mem_range.mpr (by omega))), add_comm]

end Main

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
