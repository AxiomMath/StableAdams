module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.ExactCouple
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Degenerate couples: the edge map `edgeBase N` when the rows `q ≥ 1` of `E²` are small

Let `C` be a filtered exact couple (`FilteredCouple`, for instance `FilteredCouple.ofSSet` of a
filtered simplicial set), with pages `E² p q = C.E2 p q`, abutment `H N = C.H N` and base edge map
`edgeBase N : H N ⟶ E²_{N,0}`.  This file shows that `edgeBase N` is an isomorphism, or more
generally has kernel and cokernel in a Serre class `P`, as soon as the rows `q ≥ 1` of `E²` (in
total degrees up to `N`) lie in `P`.

## Main results

* `IsSerreClass.of_filtration_quot`: a Serre class is closed under the quotient `K n / K 0` of an
  increasing filtration `K 0 ≤ ⋯ ≤ K n` whose successive quotients lie in the class
  (and `IsSerreClass.of_filtration_quot_top` for `K n = ⊤`, i.e. the quotient `M / K 0`).
* `isSerreClass_isZero`: the class of zero modules is a Serre class.
* `FilteredCouple.serre_ker_edgeBase`: if `E²_{p,q} ∈ P` for `p + q = N` and `q ≥ 1`, then
  `ker (edgeBase N) ∈ P`.
* `FilteredCouple.serre_coker_edgeBase`: if `E²_{p,q} ∈ P` for `p + q + 1 = N` and `q ≥ 1`, then
  `coker (edgeBase N) ∈ P`.
* `FilteredCouple.serre_ker_coker_edgeBase`: the combined statement under the
  hypothesis `E²_{p,q} ∈ P` for `q ≥ 1` and `p + q ≤ N`.
* `FilteredCouple.isIso_edgeBase_of_isZero` (and `isIso_edgeBase_of_forall_isZero`): if
  `E²_{p,q} = 0` for `q ≥ 1` and `p + q ≤ N`, then `edgeBase N` is an isomorphism
  `H N ≅ E²_{N,0}`.

The statements for `FilteredCouple.ofSSet` are in the section `Concrete`.

## Idea of the proof

The kernel of `edgeBase N` is `Gs N N`, a stage of the abutment filtration `Gs N`, which starts at
`0` and whose graded pieces are subquotients of `E²_{r,N-r}` (`abutment'`).  The cokernel of
`edgeBase (P + 1)` is the quotient of `E²_{P+1,0}` by the first stage of the filtration `Qfil P`,
which ends at `E²_{P+1,0}` and whose graded pieces are subquotients of `E²_{a,P-a}`
(`baseEdge_piece'`).
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits Simplicial Opposite

variable {R : Type u} [Ring R]

/-! ### Serre classes and filtrations with a nonzero first stage -/

/-- In a chain `K 0 ≤ K 1 ≤ ⋯ ≤ K n` of submodules, each contained in the next, `K 0 ≤ K n`. -/
private theorem le_of_chain {M : Type*} [AddCommGroup M] [Module R M] (K : ℕ → Submodule R M)
    (n : ℕ) (hK : ∀ r, r < n → K r ≤ K (r + 1)) : K 0 ≤ K n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih fun r hr => hK r (Nat.lt_succ_of_lt hr)).trans (hK n (Nat.lt_succ_self n))

namespace IsSerreClass

variable {P : ModuleCat.{u} R → Prop} (hP : IsSerreClass P)
include hP

/-- Closure under submodules, for a submodule of a submodule in the class. -/
theorem of_submodule_le {M : ModuleCat.{u} R} {V V' : Submodule R M} (hV : V ≤ V')
    (h : P (ModuleCat.of R V')) : P (ModuleCat.of R V) :=
  hP.of_mono (ModuleCat.ofHom (Submodule.inclusion hV))
    ((ModuleCat.mono_iff_injective _).2 (Submodule.inclusion_injective hV)) h

/-- Extension closure for the subquotients of a chain `U ≤ W ≤ V` of submodules:
`V / U` is an extension of `V / W` by `W / U`. -/
theorem of_subquot_trans {M : ModuleCat.{u} R} {U W V : Submodule R M} (hUW : U ≤ W) (hWV : W ≤ V)
    (h₁ : P (subquot U W)) (h₂ : P (subquot W V)) : P (subquot U V) := by
  let f : subquot U V →ₗ[R] subquot W V :=
    Submodule.mapQ (U.comap V.subtype) (W.comap V.subtype) LinearMap.id fun x hx => hUW hx
  let g : subquot U W →ₗ[R] subquot U V :=
    Submodule.mapQ (U.comap W.subtype) (U.comap V.subtype) (Submodule.inclusion hWV) fun x hx => hx
  have hker : LinearMap.ker f ≤ LinearMap.range g := by
    intro x hx
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    have hvW : v ∈ W := by
      have h0 : f ((U.comap V.subtype).mkQ ⟨v, hv⟩) = 0 := hx
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply,
        Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    exact ⟨Submodule.Quotient.mk ⟨v, hvW⟩, rfl⟩
  exact hP.of_ker_range f (hP.of_submodule_le hker (hP.of_range g h₁))
    (hP.of_submodule (LinearMap.range f) h₂)

/-- Induction along a finite increasing filtration, for the quotient `K n / K 0`: if all the
successive quotients `K (r + 1) / K r` lie in a Serre class `P` (which contains some module), then
so does `K n / K 0`. -/
theorem of_filtration_quot {M : ModuleCat.{u} R} (K : ℕ → Submodule R M) (n : ℕ)
    (hK : ∀ r, r < n → K r ≤ K (r + 1)) (h : ∀ r, r < n → P (subquot (K r) (K (r + 1))))
    (h0 : ∃ M' : ModuleCat.{u} R, P M') : P (subquot (K 0) (K n)) := by
  induction n with
  | zero =>
    obtain ⟨M', hM'⟩ := h0
    have : Subsingleton (subquot (K 0) (K 0)) := by
      show Subsingleton (↥(K 0) ⧸ (K 0).comap (K 0).subtype)
      rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_self]
    exact hP.of_subsingleton hM' _
  | succ n ih =>
    have hK' : ∀ r, r < n → K r ≤ K (r + 1) := fun r hr => hK r (Nat.lt_succ_of_lt hr)
    exact hP.of_subquot_trans (le_of_chain K n hK') (hK n (Nat.lt_succ_self n))
      (ih hK' fun r hr => h r (Nat.lt_succ_of_lt hr)) (h n (Nat.lt_succ_self n))

/-- Variant of `of_filtration_quot` for a filtration which ends at `⊤`: the quotient `M / K 0`
lies in the class. -/
theorem of_filtration_quot_top {M : ModuleCat.{u} R} (K : ℕ → Submodule R M) (n : ℕ)
    (hK : ∀ r, r < n → K r ≤ K (r + 1)) (hn : K n = ⊤)
    (h : ∀ r, r < n → P (subquot (K r) (K (r + 1)))) (h0 : ∃ M' : ModuleCat.{u} R, P M') :
    P (ModuleCat.of R (M ⧸ K 0)) := by
  have key := hP.of_filtration_quot K n hK h h0
  rw [hn] at key
  refine hP.of_linearEquiv (Submodule.Quotient.equiv ((K 0).comap (⊤ : Submodule R M).subtype)
    (K 0) Submodule.topEquiv ?_) key
  ext x
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.topEquiv_symm_apply_coe]

end IsSerreClass

/-! ### The class of zero modules -/

/-- The zero modules form a Serre class: they are closed under submodules, quotients and
extensions. -/
theorem isSerreClass_isZero : IsSerreClass (fun M : ModuleCat.{u} R => IsZero M) where
  of_mono f _ hN := IsZero.of_mono f hN
  of_epi f _ hM := IsZero.of_epi f hM
  of_shortExact _ hS h₁ h₃ :=
    hS.exact.isZero_of_both_zeros (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-! ### The base edge map of a degenerate couple -/

namespace FilteredCouple

open ExactCouple

variable (C : FilteredCouple R) {P : ModuleCat.{u} R → Prop}

/-- **The kernel of `edgeBase N`.**  If the `E²_{p,q}` with `p + q = N` and `q ≥ 1` lie in a
Serre class `P` (which contains some module), then so does `ker (edgeBase N)`. -/
theorem serre_ker_edgeBase (hP : IsSerreClass P) (h0 : ∃ M, P M) (N : ℕ)
    (h : ∀ p q, p + q = N → 1 ≤ q → P (C.E2 p q)) :
    P (ModuleCat.of R (LinearMap.ker (C.edgeBase N).hom)) := by
  rw [C.ker_edgeBase N]
  refine hP.of_filtration (C.Gs N) N (fun r _ => C.Gs_mono N (Nat.le_succ r)) ?_ ?_
  · obtain ⟨M, hM⟩ := h0
    have : Subsingleton ↥(C.Gs N 0) := by rw [C.Gs_zero N]; infer_instance
    exact hP.of_subsingleton hM _
  · intro r hr
    obtain ⟨q, hq⟩ : ∃ q, r + q = N := ⟨N - r, by omega⟩
    exact hP.of_isSubquotient (C.abutment' r q N hq) (h r q hq (by omega))

/-- **The cokernel of `edgeBase N`.**  If the `E²_{p,q}` with `p + q + 1 = N` and `q ≥ 1` lie in a
Serre class `P` (which contains some module), then so does `coker (edgeBase N)`, the quotient of
`E²_{N,0}` by the image of `edgeBase N`. -/
theorem serre_coker_edgeBase (hP : IsSerreClass P) (h0 : ∃ M, P M) (N : ℕ)
    (h : ∀ p q, p + q + 1 = N → 1 ≤ q → P (C.E2 p q)) :
    P (ModuleCat.of R (C.E2 N 0 ⧸ LinearMap.range (C.edgeBase N).hom)) := by
  cases N with
  | zero =>
    obtain ⟨M, hM⟩ := h0
    have : Subsingleton (C.E2 0 0 ⧸ LinearMap.range (C.edgeBase 0).hom) := by
      rw [Submodule.Quotient.subsingleton_iff]
      exact C.range_edgeBase_zero
    exact hP.of_subsingleton hM _
  | succ n =>
    rw [C.range_edgeBase_succ n, ← C.Qfil_zero n]
    refine hP.of_filtration_quot_top (C.Qfil n) n (fun r hr => C.Qfil_mono n r hr.le)
      (C.Qfil_self n) (fun r hr => ?_) h0
    exact hP.of_isSubquotient (C.baseEdge_piece' r (n - r) n (by omega) (by omega))
      (h r (n - r) (by omega) (by omega))

/-- **Kernel and cokernel of `edgeBase N`.**  If the `E²_{p,q}` with `q ≥ 1` and `p + q ≤ N` lie in
a Serre class `P` (which contains some module), then so do `ker (edgeBase N)` and
`coker (edgeBase N)`. -/
theorem serre_ker_coker_edgeBase (hP : IsSerreClass P) (h0 : ∃ M, P M) (N : ℕ)
    (h : ∀ p q, 1 ≤ q → p + q ≤ N → P (C.E2 p q)) :
    P (ModuleCat.of R (LinearMap.ker (C.edgeBase N).hom)) ∧
      P (ModuleCat.of R (C.E2 N 0 ⧸ LinearMap.range (C.edgeBase N).hom)) :=
  ⟨C.serre_ker_edgeBase hP h0 N fun p q hpq hq => h p q hq hpq.le,
    C.serre_coker_edgeBase hP h0 N fun p q hpq hq => h p q hq (by omega)⟩

/-- **`edgeBase N` is an isomorphism** `H_N ≅ E²_{N,0}` if the `E²_{p,q}` with `q ≥ 1` and
`p + q ≤ N` vanish. -/
theorem isIso_edgeBase_of_isZero (N : ℕ)
    (h : ∀ p q, 1 ≤ q → p + q ≤ N → IsZero (C.E2 p q)) : IsIso (C.edgeBase N) := by
  obtain ⟨hk, hc⟩ := C.serre_ker_coker_edgeBase isSerreClass_isZero
    ⟨_, isZero_zero (ModuleCat.{u} R)⟩ N h
  have hk' : Subsingleton (LinearMap.ker (C.edgeBase N).hom) :=
    ModuleCat.subsingleton_of_isZero hk
  have hc' : Subsingleton (C.E2 N 0 ⧸ LinearMap.range (C.edgeBase N).hom) :=
    ModuleCat.subsingleton_of_isZero hc
  have hinj : Function.Injective (C.edgeBase N).hom := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker (C.edgeBase N).hom) 0)
  have hsurj : Function.Surjective (C.edgeBase N).hom :=
    LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hc')
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩

/-- **`edgeBase N` is an isomorphism for all `N`** if all the `E²_{p,q}` with `q ≥ 1` vanish. -/
theorem isIso_edgeBase_of_forall_isZero (h : ∀ p q, 1 ≤ q → IsZero (C.E2 p q)) (N : ℕ) :
    IsIso (C.edgeBase N) :=
  C.isIso_edgeBase_of_isZero N fun p q hq _ => h p q hq

end FilteredCouple

/-! ### The filtered simplicial set -/

section Concrete

variable (A : ModuleCat.{u} R) {X : SSet.{u}} (fil : ℕ → X.Subcomplex) (hmono : Monotone fil)
  (hbot : fil 0 = ⊥) (hfil : ∀ N : ℕ, ∀ x : X _⦋N⦌, x ∈ (fil (N + 1)).obj (op ⦋N⦌))
  {P : ModuleCat.{u} R → Prop}

include hmono hbot hfil

/-- **The kernel of `edgeBase N`** for a filtered simplicial set.  If the `E²_{p,q}` with
`p + q = N` and `q ≥ 1` lie in a Serre class `P` (which contains some module), then so does
`ker (edgeBase N)`. -/
theorem serre_ker_edgeBase (hP : IsSerreClass P) (h0 : ∃ M, P M) (N : ℕ)
    (h : ∀ p q, p + q = N → 1 ≤ q → P (E2 A fil hmono p q)) :
    P (ModuleCat.of R (LinearMap.ker (edgeBase A fil hmono hbot hfil N).hom)) :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).serre_ker_edgeBase hP h0 N h

/-- **`edgeBase N` is an isomorphism for all `N`** for a filtered simplicial set if all the
`E²_{p,q}` with `q ≥ 1` vanish. -/
theorem isIso_edgeBase_of_forall_isZero (h : ∀ p q, 1 ≤ q → IsZero (E2 A fil hmono p q))
    (N : ℕ) : IsIso (edgeBase A fil hmono hbot hfil N) :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).isIso_edgeBase_of_forall_isZero h N

end Concrete

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
