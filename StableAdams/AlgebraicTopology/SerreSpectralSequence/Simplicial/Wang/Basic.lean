module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.EdgeMap.Transgression
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style

/-!
# Basic lemmas for the two-column (Wang) exact sequence

This file collects the elementary chase lemmas that are used to construct the Wang sequence of a
filtered couple whose `E²`-page is concentrated in the columns `0` and `n`.

* `ExactCouple.E2conn p q M h : E²_{p,q} ⟶ D p M` (`M + 1 = p + q`): the connecting map
  `[z] ↦ k z`, a generalisation of `FilteredCouple.kappa` to arbitrary `q`.
* `FilteredCouple.exists_split_of_isZero_E2`: if `E²_{p,s} = 0`, then every `x ∈ D (p+1) M` is
  `k w + tr x'`.
* `Gs_le_of_isZero`, `Kfib_le_of_isZero`: the filtrations `Gs`, `Kfib` are stationary across
  vanishing columns.
* `transPhiW n M : E²_{0,M} ⟶ D n M`, the map induced by `D 1 M → D n M`, a generalisation of
  `FilteredCouple.transPhi`; its kernel is `Kfib M (n - 2)`.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits

variable {R : Type u} [Ring R]

/-! ### The connecting map on `E²` -/

namespace ExactCouple

variable (C : ExactCouple R)

/-- The map from the cycles of `E¹_{p,q}` to `D p M` (for `M + 1 = p + q`) given by the connecting
map `k`. -/
noncomputable def E2connCycles (p q M : ℕ) (h : M + 1 = p + q) :
    ↥(LinearMap.ker (C.E2cx p q).g.hom) →ₗ[R] C.D p M :=
  (C.k p (p + q) M h).hom ∘ₗ (LinearMap.ker (C.E2cx p q).g.hom).subtype

/-- `E2connCycles` kills the boundaries. -/
theorem E2connCycles_boundary (p q M : ℕ) (h : M + 1 = p + q) (y : C.E1 (p + 1) q)
    (hy : (C.E2cx p q).g ((C.E2cx p q).f y) = 0) :
    C.E2connCycles p q M h ⟨(C.E2cx p q).f y, hy⟩ = 0 := by
  show C.k p (p + q) M h (C.d1 p q y) = 0
  rw [d1_apply]
  exact C.k_j _ _ _ _ _

/-- The connecting map `E²_{p,q} ⟶ D p M` (for `M + 1 = p + q`), induced by `z ↦ k z`.  For
`p = P + 1`, `q = 0` it is `FilteredCouple.kappa`. -/
noncomputable def E2conn (p q M : ℕ) (h : M + 1 = p + q) : C.E2 p q ⟶ C.D p M :=
  homologyDesc (C.E2cx p q) (C.E2connCycles p q M h) (C.E2connCycles_boundary p q M h)

/-- `E2conn` on the class of a cycle `z` is `k z`. -/
theorem E2conn_cycleClass (p q M : ℕ) (h : M + 1 = p + q)
    (z : ↥(LinearMap.ker (C.E2cx p q).g.hom)) :
    C.E2conn p q M h (cycleClass (C.E2cx p q) z) = C.k p (p + q) M h z.1 :=
  homologyDesc_cycleClass (C.E2cx p q) (C.E2connCycles p q M h) (C.E2connCycles_boundary p q M h) z

end ExactCouple

namespace FilteredCouple

open ExactCouple

variable (C : FilteredCouple R)

/-- For `q = 0` the connecting map `E2conn` is `kappa`. -/
theorem E2conn_succ_zero (P : ℕ) (h : P + 1 = P + 1 + 0) :
    C.E2conn (P + 1) 0 P h = C.kappa P := rfl

/-! ### Splitting along a vanishing `E²`-term -/

/-- If `E²_{p,s} = 0` (with `p + s = M`), then every `x ∈ H_M(F_{p+1})` is the sum of an element
`k w` (`w ∈ E¹_{p+1,s}`) and an element of the image of `H_M(F_p)`. -/
theorem exists_split_of_isZero_E2 {p s M N : ℕ} (hM : p + s = M) (hN : p + 1 + s = N)
    (hz : IsZero (C.E2 p s)) (x : C.D (p + 1) M) :
    ∃ (w : C.E (p + 1) N) (x' : C.D p M),
      x = C.k (p + 1) N M (by omega) w + C.tr (Nat.le_succ p) M x' := by
  subst hM
  subst hN
  have hcyc : (C.E2cx p s).g (C.j p (p + s) x) = 0 := C.dOut_j p s x
  have h0 : cycleClass (C.E2cx p s) ⟨C.j p (p + s) x, hcyc⟩ = 0 := by
    have h := ModuleCat.subsingleton_of_isZero hz
    exact @Subsingleton.elim _ h _ _
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff (C.E2cx p s) ⟨C.j p (p + s) x, hcyc⟩).1 h0
  have hw' : C.j p (p + s) (C.k (p + 1) (p + 1 + s) (p + s) (by omega) w) =
      C.j p (p + s) x := by
    rw [← C.d1_apply p s w]
    exact hw
  have hz' : C.j p (p + s) (x - C.k (p + 1) (p + 1 + s) (p + s) (by omega) w) = 0 := by
    rw [map_sub, hw', sub_self]
  obtain ⟨x', hx'⟩ := C.exact_j p (p + s) _ hz'
  refine ⟨w, x', ?_⟩
  rw [hx']
  abel

/-! ### Stationarity of the filtrations across vanishing terms -/

/-- If `E²_{p,s} = 0` with `p + s = N`, then `Gs N (p + 1) ≤ Gs N p`. -/
theorem Gs_succ_le_of_isZero {p s N : ℕ} (h : p + s = N) (hz : IsZero (C.E2 p s)) :
    C.Gs N (p + 1) ≤ C.Gs N p :=
  IsSubquotient.le_of_isZero hz (C.abutment' p s N h)

/-- If `E²_{p,N-p} = 0` for `a ≤ p < b` (and `b ≤ N + 1`), then `Gs N b ≤ Gs N a`. -/
theorem Gs_le_of_isZero (N a b : ℕ) (hab : a ≤ b) (hb : b ≤ N + 1)
    (hz : ∀ p, a ≤ p → p < b → IsZero (C.E2 p (N - p))) : C.Gs N b ≤ C.Gs N a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact le_trans (C.Gs_succ_le_of_isZero (p := b) (s := N - b) (by omega) (hz b hab (by omega)))
      (ih (by omega) (fun p hp hp' => hz p hp (by omega)))

/-- If `E²_{m+2,s} = 0` with `m + 2 + s = q + 1`, then `Kfib q (m + 1) ≤ Kfib q m`. -/
theorem Kfib_succ_le_of_isZero {m s q : ℕ} (h : m + 2 + s = q + 1) (hz : IsZero (C.E2 (m + 2) s)) :
    C.Kfib q (m + 1) ≤ C.Kfib q m :=
  IsSubquotient.le_of_isZero hz (C.fibreEdge_piece q m s h)

/-- If `E²_{m+2,q-1-m} = 0` for `a ≤ m < b` (and `b ≤ q`), then `Kfib q b ≤ Kfib q a`. -/
theorem Kfib_le_of_isZero (q a b : ℕ) (hab : a ≤ b) (hb : b ≤ q)
    (hz : ∀ m, a ≤ m → m < b → IsZero (C.E2 (m + 2) (q - 1 - m))) : C.Kfib q b ≤ C.Kfib q a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact le_trans (C.Kfib_succ_le_of_isZero (m := b) (s := q - 1 - b) (by omega)
      (hz b hab (by omega))) (ih (by omega) (fun m hm hm' => hz m hm (by omega)))

/-! ### The map `transPhiW : E²_{0,M} ⟶ D n M` -/

/-- The map `E²_{0,M} ⟶ H_M(F_n)` (for `2 ≤ n`) induced by `H_M(F₁) → H_M(F_n)`; for
`n = M + 2` this is `transPhi`. -/
noncomputable def transPhiW (n M : ℕ) (hn : 2 ≤ n) : C.E2 0 M ⟶ C.D n M :=
  C.fibLiftAt M M (Nat.zero_add M) ≫ C.tr hn M

/-- `transPhiW` on elements. -/
theorem transPhiW_apply (n M : ℕ) (hn : 2 ≤ n) (e : C.E2 0 M) :
    C.transPhiW n M hn e = C.tr hn M (C.fibLiftAt M M (Nat.zero_add M) e) := rfl

/-- For `n = M + 1` and the last index `M = m + 1`, `transPhiW` is `transPhi`. -/
theorem transPhiW_succ_succ (m : ℕ) (hn : 2 ≤ m + 1 + 1) :
    C.transPhiW (m + 1 + 1) (m + 1) hn = C.transPhi m := rfl

/-- The kernel of `transPhiW n M` is `Kfib M (n - 2)`. -/
theorem mem_Kfib_iff_transPhiW (n M : ℕ) (hn : 2 ≤ n) (e : C.E2 0 M) :
    e ∈ C.Kfib M (n - 2) ↔ C.transPhiW n M hn e = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact C.mem_Kfib_iff M m M (Nat.zero_add M) e

/-- `e ∈ Kfib M (n - 1)` iff the image of `transPhiW n M e` in `D (n+1) M` vanishes. -/
theorem mem_Kfib_pred_iff_transPhiW (n M : ℕ) (hn : 2 ≤ n) (e : C.E2 0 M) :
    e ∈ C.Kfib M (n - 1) ↔ C.tr (Nat.le_succ n) M (C.transPhiW n M hn e) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show e ∈ C.Kfib M (m + 1) ↔ _
  rw [C.mem_Kfib_iff M (m + 1) M (Nat.zero_add M) e, transPhiW_apply, tr_tr_apply]

/-- `transPhiW n M` is injective as soon as `Kfib M (n - 2)` vanishes. -/
theorem transPhiW_injective (n M : ℕ) (hn : 2 ≤ n) (hK : C.Kfib M (n - 2) = ⊥) :
    Function.Injective (C.transPhiW n M hn).hom := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  have : e ∈ C.Kfib M (n - 2) := (C.mem_Kfib_iff_transPhiW n M hn e).2 he
  rw [hK] at this
  exact (Submodule.mem_bot R).1 this

/-- The image of `transPhiW n M` lies in the image of `H_M(F₁) → H_M(F_n)`. -/
theorem exists_transPhiW_eq (n M : ℕ) (hn : 2 ≤ n) (e : C.E2 0 M) :
    ∃ x : C.D 1 M, C.transPhiW n M hn e = C.tr (by omega : 1 ≤ n) M x := by
  obtain ⟨x, hx⟩ := C.exists_fibLiftAt_eq M M (Nat.zero_add M) e
  refine ⟨x, ?_⟩
  rw [transPhiW_apply, hx, tr_tr_apply]

/-- Every image of `H_M(F₁) → H_M(F_n)` lies in the image of `transPhiW n M`. -/
theorem exists_eq_transPhiW (n M : ℕ) (hn : 2 ≤ n) (x : C.D 1 M) :
    ∃ e : C.E2 0 M, C.transPhiW n M hn e = C.tr (by omega : 1 ≤ n) M x := by
  obtain ⟨e, he⟩ := C.exists_fibLiftAt_eq_tr M M (Nat.zero_add M) x
  refine ⟨e, ?_⟩
  rw [transPhiW_apply, he, tr_tr_apply]

/-! ### Vanishing of `Kfib` and `Gs`-stationarity in a two-column couple -/

/-- In a couple whose `E²` is concentrated in columns `0` and `n ≥ 2`, `Kfib M (n - 2) = ⊥` as soon
as `n ≤ M + 1`. -/
theorem Kfib_pred_pred_eq_bot_of_col {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (M : ℕ) (hM : n ≤ M + 1) :
    C.Kfib M (n - 2) = ⊥ := by
  have h := C.Kfib_le_of_isZero M 0 (n - 2) (Nat.zero_le _) (by omega)
    (fun m _ hm => hcol (m + 2) _ (by omega) (by omega))
  rw [C.Kfib_zero M] at h
  exact le_bot_iff.1 h

/-- In a couple whose `E²` is concentrated in columns `0` and `n ≥ 2`,
`Kfib M M = Kfib M (n - 1)` as soon as `n ≤ M + 1`. -/
theorem Kfib_self_eq_Kfib_pred_of_col {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (M : ℕ) (hM : n ≤ M + 1) :
    C.Kfib M M = C.Kfib M (n - 1) := by
  refine le_antisymm ?_ (C.Kfib_mono M (by omega))
  exact C.Kfib_le_of_isZero M (n - 1) M (by omega) le_rfl
    (fun m hm _ => hcol (m + 2) _ (by omega) (by omega))

end FilteredCouple

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
