module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Wang.Differential
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Wang.Projection
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# The Wang exact sequence of a two-column filtered couple

Let `C` be a filtered couple (`FilteredCouple`, for instance `FilteredCouple.ofSSet` of a filtered
simplicial set) and `n ≥ 2` such that the `E²`-page is concentrated in the columns `0` and `n`:
`hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)`.  Then all the differentials `d^r`, `r ≠ n`, of
the spectral sequence vanish, and the only possibly nonzero one is `d^n : E²_{n,q} ⟶ E²_{0,q+n-1}`.

## Main definitions and results

* `FilteredCouple.wangπ hcol q : H_{q+n} ⟶ E²_{n,q}`: the projection to the top graded piece
  (induced by `H_{q+n}(F_{n+1}) ↠ H_{q+n}(X)` and `j`).
* `FilteredCouple.wangθ hn hcol q : E²_{n,q} ⟶ E²_{0,q+n-1}`: the differential `d^n`.
* `ker_wangθ_eq_range_wangπ`, `ker_edgeFib_eq_range_wangθ`: exactness of
  `H_{q+n} ⟶ E²_{n,q} ⟶ E²_{0,q+n-1} ⟶ H_{q+n-1}` (with the maps `wangπ`, `wangθ` and the edge
  map `edgeFib`) at the two middle terms.
* `injective_edgeFib_of_add_two_le`: the edge map `E²_{0,N} ⟶ H_N` is injective for `N + 2 ≤ n`.
* `isIso_wangθ_of_acyclic`, `isZero_E2_zero_of_acyclic`: if moreover `H_N = 0` for `N ≥ 1`, then
  `d^n : E²_{n,q} ≅ E²_{0,q+n-1}` is an isomorphism for all `q`, and `E²_{0,N} = 0` for
  `1 ≤ N ≤ n - 2`.

The statements for `FilteredCouple.ofSSet` are in the section `Concrete`.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits Simplicial Opposite

variable {R : Type u} [Ring R]

namespace FilteredCouple

open ExactCouple

variable (C : FilteredCouple R) {n : ℕ}

/-- **The Wang projection** `H_{q+n} ⟶ E²_{n,q}` of a couple whose `E²`-page is concentrated in the
columns `0` and `n`: the class of `j y ∈ E¹_{n,q}` for any `y ∈ H_{q+n}(F_{n+1})` mapping to the
given class of `H_{q+n}`. -/
noncomputable def wangπ (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ) :
    C.H (q + n) ⟶ C.E2 n q :=
  C.wangπAt hcol q (q + n) (Nat.add_comm n q)

/-- **The Wang differential** `d^n : E²_{n,q} ⟶ E²_{0,q+n-1}` of a couple whose `E²`-page is
concentrated in the columns `0` and `n ≥ 2`. -/
noncomputable def wangθ (hn : 2 ≤ n) (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ) :
    C.E2 n q ⟶ C.E2 0 (q + n - 1) :=
  C.wangθAt hn hcol q (q + n - 1) (by omega)

/-- **Exactness at `E²_{n,q}`**: the kernel of the Wang differential is the image of the Wang
projection. -/
theorem ker_wangθ_eq_range_wangπ (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ) :
    LinearMap.ker (C.wangθ hn hcol q).hom = LinearMap.range (C.wangπ hcol q).hom := by
  rw [wangθ, wangπ, C.ker_wangθAt hn hcol q (q + n - 1) (by omega),
    C.range_wangπAt_eq_ker_E2conn hcol q (q + n) (q + n - 1) (Nat.add_comm n q) (by omega)]

/-- **Exactness at `E²_{0,q+n-1}`**: the kernel of the edge map `E²_{0,q+n-1} ⟶ H_{q+n-1}` is the
image of the Wang differential. -/
theorem ker_edgeFib_eq_range_wangθ (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ) :
    LinearMap.ker (C.edgeFib (q + n - 1)).hom = LinearMap.range (C.wangθ hn hcol q).hom :=
  (C.range_wangθAt hn hcol q (q + n - 1) (by omega)).symm

/-! ### The edge map in low degrees -/

/-- For `N + 2 ≤ n` the edge map `E²_{0,N} ⟶ H_N` is injective. -/
theorem injective_edgeFib_of_add_two_le (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q))
    (N : ℕ) (hN : N + 2 ≤ n) : Function.Injective (C.edgeFib N).hom := by
  refine LinearMap.ker_eq_bot.1 ?_
  rw [← C.Kfib_top N, ← le_bot_iff, ← C.Kfib_zero N]
  exact C.Kfib_le_of_isZero N 0 N (Nat.zero_le _) le_rfl
    (fun m _ hm => hcol (m + 2) _ (by omega) (by omega))

/-! ### Acyclic total space -/

/-- If the total space is acyclic (`H_N = 0` for `N ≥ 1`), the Wang differential
`d^n : E²_{n,q} ⟶ E²_{0,q+n-1}` is an isomorphism for every `q`. -/
theorem isIso_wangθ_of_acyclic (hn : 2 ≤ n) (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q))
    (hH : ∀ N, 1 ≤ N → IsZero (C.H N)) (q : ℕ) : IsIso (C.wangθ hn hcol q) := by
  have hinj : Function.Injective (C.wangθ hn hcol q).hom := by
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    have he' : e ∈ LinearMap.ker (C.wangθ hn hcol q).hom := he
    rw [C.ker_wangθ_eq_range_wangπ hn hcol q] at he'
    obtain ⟨h, rfl⟩ := he'
    have : Subsingleton (C.H (q + n)) := ModuleCat.subsingleton_of_isZero (hH _ (by omega))
    rw [Subsingleton.elim h 0, map_zero]
  have hsurj : Function.Surjective (C.wangθ hn hcol q).hom := by
    refine LinearMap.range_eq_top.1 ?_
    rw [← C.ker_edgeFib_eq_range_wangθ hn hcol q, LinearMap.ker_eq_top]
    have : Subsingleton (C.H (q + n - 1)) := ModuleCat.subsingleton_of_isZero (hH _ (by omega))
    exact LinearMap.ext fun e => Subsingleton.elim _ _
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩

/-- If the total space is acyclic (`H_N = 0` for `N ≥ 1`), then `E²_{0,N} = 0` for
`1 ≤ N ≤ n - 2`. -/
theorem isZero_E2_zero_of_acyclic (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q))
    (hH : ∀ N, 1 ≤ N → IsZero (C.H N)) (N : ℕ) (h1 : 1 ≤ N) (h2 : N + 2 ≤ n) :
    IsZero (C.E2 0 N) := by
  have hinj := C.injective_edgeFib_of_add_two_le hcol N h2
  have : Subsingleton (C.H N) := ModuleCat.subsingleton_of_isZero (hH N h1)
  have hs : Subsingleton (C.E2 0 N) := hinj.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end FilteredCouple

/-! ### The filtered simplicial set -/

section Concrete

variable (A : ModuleCat.{u} R) {X : SSet.{u}} (fil : ℕ → X.Subcomplex) (hmono : Monotone fil)
  (hbot : fil 0 = ⊥) (hfil : ∀ N : ℕ, ∀ x : X _⦋N⦌, x ∈ (fil (N + 1)).obj (op ⦋N⦌))
  {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (E2 A fil hmono p q))

include hmono hbot hfil hcol

/-- **The Wang projection** `H_{q+n}(X) ⟶ E²_{n,q}` for a filtered simplicial set whose `E²`-page is
concentrated in the columns `0` and `n`. -/
noncomputable def wangπ (q : ℕ) : SSet.homology X A (q + n) ⟶ E2 A fil hmono n q :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).wangπ hcol q

/-- **The Wang differential** `d^n : E²_{n,q} ⟶ E²_{0,q+n-1}` for a filtered simplicial set whose
`E²`-page is concentrated in the columns `0` and `n ≥ 2`. -/
noncomputable def wangθ (hn : 2 ≤ n) (q : ℕ) :
    E2 A fil hmono n q ⟶ E2 A fil hmono 0 (q + n - 1) :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).wangθ hn hcol q

/-- If `X` is acyclic (`H_N(X) = 0` for `N ≥ 1`), the Wang differential
`d^n : E²_{n,q} ⟶ E²_{0,q+n-1}` is an isomorphism for every `q`. -/
theorem isIso_wangθ_of_acyclic (hn : 2 ≤ n)
    (hH : ∀ N, 1 ≤ N → IsZero (SSet.homology X A N : ModuleCat.{u} R)) (q : ℕ) :
    IsIso (wangθ A fil hmono hbot hfil hcol hn q) :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).isIso_wangθ_of_acyclic hn hcol hH q

/-- If `X` is acyclic (`H_N(X) = 0` for `N ≥ 1`), then `E²_{0,N} = 0` for `1 ≤ N ≤ n - 2`. -/
theorem isZero_E2_zero_of_acyclic
    (hH : ∀ N, 1 ≤ N → IsZero (SSet.homology X A N : ModuleCat.{u} R)) (N : ℕ) (h1 : 1 ≤ N)
    (h2 : N + 2 ≤ n) : IsZero (E2 A fil hmono 0 N) :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).isZero_E2_zero_of_acyclic hcol hH N h1 h2

end Concrete

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
