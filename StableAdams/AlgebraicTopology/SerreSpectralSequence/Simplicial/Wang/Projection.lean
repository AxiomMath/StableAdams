module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Wang.Basic
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Wang.TransitionStability

/-!
# The Wang projection `H_{n+q}(X) → E²_{n,q}`

Let `C` be a filtered couple whose `E²`-page vanishes outside the columns `0` and `n`
(`hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)`).

* `wangAux n q : H_{n+q}(F_{n+1}) → E²_{n,q}` sends `y` to the class of `j y ∈ E¹_{n,q}`.
* `wangπCore hcol q : H_{n+q}(X) ⟶ E²_{n,q}` is the induced map out of `H_{n+q}(X)`; it is
  well defined since `H_{n+q}(F_{n+1}) → H_{n+q}(X)` is onto (`exists_ι_eq_of_col`) and its kernel
  is killed by `wangAux` (`exists_d1_eq_of_ι_eq_zero`).  `wangπAt hcol q N hN` is the same map read
  in an equal total degree `N` (`n + q = N`).

## Main result

* `range_wangπAt_eq_ker_E2conn`: exactness `H_N(X) ⟶ E²_{n,q} ⟶ H_M(F_n)` at `E²_{n,q}`
  (for `M + 1 = n + q`).
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits

variable {R : Type u} [Ring R]

namespace FilteredCouple

open ExactCouple

variable (C : FilteredCouple R)

/-! ### The auxiliary map on `H_{n+q}(F_{n+1})` -/

/-- `y ↦ [j y] ∈ E²_{n,q}` for `y ∈ H_{n+q}(F_{n+1})`; for `q = 0` this is `edgeBaseAux n`. -/
noncomputable def wangAux (n q : ℕ) : C.D (n + 1) (n + q) →ₗ[R] C.E2 n q :=
  cycleClass (C.E2cx n q) ∘ₗ
    (C.j n (n + q)).hom.codRestrict (LinearMap.ker (C.E2cx n q).g.hom)
      (fun x => LinearMap.mem_ker.2 (C.dOut_j n q x))

/-- `wangAux` on elements: the class of the cycle `j y`. -/
theorem wangAux_apply (n q : ℕ) (y : C.D (n + 1) (n + q)) :
    C.wangAux n q y =
      cycleClass (C.E2cx n q) ⟨C.j n (n + q) y, LinearMap.mem_ker.2 (C.dOut_j n q y)⟩ :=
  rfl

/-- `wangAux y` vanishes iff `j y` is a `d¹`-boundary. -/
theorem wangAux_eq_zero_iff (n q : ℕ) (x : C.D (n + 1) (n + q)) :
    C.wangAux n q x = 0 ↔ ∃ w : C.E (n + 1) (n + 1 + q), C.d1 n q w = C.j n (n + q) x :=
  cycleClass_eq_zero_iff (C.E2cx n q) ⟨C.j n (n + q) x, LinearMap.mem_ker.2 (C.dOut_j n q x)⟩

/-- In a two-column couple, `wangAux` kills the kernel of `H_{n+q}(F_{n+1}) → H_{n+q}(X)`. -/
theorem wangAux_kernel {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ)
    (x : C.D (n + 1) (n + q)) (hx : C.ι (n + 1) (n + q) x = 0) : C.wangAux n q x = 0 :=
  (C.wangAux_eq_zero_iff n q x).2 (C.exists_d1_eq_of_ι_eq_zero hcol q x hx)

/-! ### The projection `wangπ` -/

/-- **The Wang projection** `H_{n+q}(X) ⟶ E²_{n,q}`: it sends the image `ι y` of
`y ∈ H_{n+q}(F_{n+1})` to the class of `j y ∈ E¹_{n,q}`. -/
noncomputable def wangπCore {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ) :
    C.H (n + q) ⟶ C.E2 n q :=
  ModuleCat.ofHom (liftOfSurjective (C.ι (n + 1) (n + q)).hom
    (fun h => by obtain ⟨y, hy⟩ := C.exists_ι_eq_of_col hcol q h; exact ⟨y, hy⟩)
    (C.wangAux n q) (C.wangAux_kernel hcol q))

/-- `wangπCore` is induced by `wangAux` through `H_{n+q}(F_{n+1}) ↠ H_{n+q}(X)`. -/
theorem wangπCore_ι {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ)
    (y : C.D (n + 1) (n + q)) :
    C.wangπCore hcol q (C.ι (n + 1) (n + q) y) = C.wangAux n q y :=
  liftOfSurjective_apply _ _ _ _ y

/-- The Wang projection `H_N(X) ⟶ E²_{n,q}`, read in an equal total degree `N` (`n + q = N`). -/
noncomputable def wangπAt {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q N : ℕ)
    (hN : n + q = N) : C.H N ⟶ C.E2 n q := by
  subst hN
  exact C.wangπCore hcol q

/-- For `N = n + q` literally, `wangπAt` is `wangπCore`. -/
theorem wangπAt_rfl {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ) :
    C.wangπAt hcol q (n + q) rfl = C.wangπCore hcol q :=
  rfl

/-- `wangπAt` sends the image `ι y` of `y ∈ H_{n+q}(F_{n+1})` to the class of `j y`. -/
theorem wangπAt_ι {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ)
    (y : C.D (n + 1) (n + q)) :
    C.wangπAt hcol q (n + q) rfl (C.ι (n + 1) (n + q) y) = C.wangAux n q y :=
  C.wangπCore_ι hcol q y

/-! ### Exactness at `E²_{n,q}`: the image of the Wang projection -/

/-- **(P3)** In a two-column couple, the image of the Wang projection `H_N(X) ⟶ E²_{n,q}`
(`n + q = N`) is the kernel of the connecting map `E²_{n,q} ⟶ H_M(F_n)` (`M + 1 = n + q`). -/
theorem range_wangπAt_eq_ker_E2conn {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q))
    (q N M : ℕ) (hN : n + q = N) (hM : M + 1 = n + q) :
    LinearMap.range (C.wangπAt hcol q N hN).hom = LinearMap.ker (C.E2conn n q M hM).hom := by
  subst hN
  ext e
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨y, rfl⟩ := C.exists_ι_eq_of_col hcol q h
    show C.E2conn n q M hM (C.wangπAt hcol q (n + q) rfl (C.ι (n + 1) (n + q) y)) = 0
    rw [C.wangπAt_ι, C.wangAux_apply, C.E2conn_cycleClass]
    exact C.k_j _ _ _ _ _
  · intro he
    obtain ⟨z, rfl⟩ := cycleClass_surjective (C.E2cx n q) e
    have hz : C.k n (n + q) M hM z.1 = 0 := by
      rw [← C.E2conn_cycleClass n q M hM z]
      exact he
    obtain ⟨y, hy⟩ := C.exact_k n (n + q) M hM z.1 hz
    refine ⟨C.ι (n + 1) (n + q) y, ?_⟩
    show C.wangπAt hcol q (n + q) rfl (C.ι (n + 1) (n + q) y) = _
    rw [C.wangπAt_ι, C.wangAux_apply]
    congr 1
    exact Subtype.ext hy

end FilteredCouple

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
