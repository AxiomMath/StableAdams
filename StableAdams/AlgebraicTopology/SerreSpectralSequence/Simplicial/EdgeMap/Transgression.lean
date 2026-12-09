module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.ExactCouple
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style

/-!
# The transgression and the Serre exact sequence in low degrees

Let `C` be a filtered exact couple (`FilteredCouple`, for instance `FilteredCouple.ofSSet` of a
filtered simplicial set), with pages `E² p q = C.E2 p q`, abutment `H N = C.H N`, and the edge maps
`edgeBase p : H_p ⟶ E²_{p,0}` and `edgeFib q : E²_{0,q} ⟶ H_q`.

Fix `m = n + 2 ≥ 2` and assume the vanishing of the `E²`-terms that could interfere with the
differential `d^m : E^m_{m,0} → E^m_{0,m-1}`:

* `E²_{p,s} = 0` for `p + s = m` and `2 ≤ p ≤ m - 1` (the sources of the differentials
  `d^r : E^r_{r,m-r} → E^r_{0,m-1}`, `2 ≤ r ≤ m - 1`, which would cut down `E^r_{0,m-1}`);
* `E²_{a,b} = 0` for `a + b = m - 1` and `1 ≤ a ≤ m - 2` (the targets of the differentials
  `d^r : E^r_{m,0} → E^r_{m-r,r-1}`, `2 ≤ r ≤ m - 1`, which would cut down `E^r_{m,0}`).

## Main results

* `transgression`: the transgression `τ : E²_{m,0} ⟶ E²_{0,m-1}`.  It is the unique map with
  `transPhi ∘ τ = κ` (`transPhi_transgression`), where `transPhi : E²_{0,m-1} ⟶ H_{m-1}(F_m)` is
  induced by `H_{m-1}(F_1) → H_{m-1}(F_m)` and `κ : E²_{m,0} ⟶ H_{m-1}(F_m)` is the connecting map
  (`kappa`); on the class of a cycle `z ∈ E¹_{m,0}` it is `z ↦ k z`
  (`transPhi_transgression_cycleClass`).
* `ker_transgression`, `range_transgression`: the sequence
  `H_m(X) ⟶ E²_{m,0} ⟶ E²_{0,m-1} ⟶ H_{m-1}(X)`, with maps `edgeBase m`, `τ`, `edgeFib (m-1)`, is
  exact at the two middle terms (the Serre exact sequence in this range); no assumption on `H` is
  needed.

## Idea of the proof

Write `P = m - 1`.  Both `κ` and `transPhi` land in `H_P(F_m)`.  The filtration `Kfib` of
`E²_{0,P}` has graded pieces which are subquotients of `E²_{p,m-p}`, `2 ≤ p ≤ m - 1`
(`fibreEdge_piece`), so `transPhi` is injective (`transPhi_injective`).  The filtration `Qfil` of
`E²_{m,0}` has graded pieces which are subquotients of `E²_{a,P-a}`, `1 ≤ a ≤ P - 1`
(`baseEdge_piece`), so the image of `κ` lies in the image of `H_P(F_1)`, hence of `transPhi`
(`range_kappa_le_range_transPhi`).  Thus `τ = transPhi⁻¹ ∘ κ`.  Finally `ker τ = ker κ` is the image
of `edgeBase` (`range_edgeBase_succ`), and `e ∈ range τ` iff `transPhi e` dies in `H_P(F_{m+1})`,
i.e. iff `e ∈ ker (edgeFib P)` (`Kfib_top`).
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits Simplicial Opposite

variable {R : Type u} [Ring R]

/-- A subquotient `V / U` of a zero module is trivial, that is `V ≤ U`. -/
theorem IsSubquotient.le_of_isZero {M E : ModuleCat.{u} R} {U V : Submodule R M} (hE : IsZero E)
    (h : IsSubquotient (subquot U V) E) : V ≤ U := by
  obtain ⟨W, g, hg⟩ := h
  have : Subsingleton E := ModuleCat.subsingleton_of_isZero hE
  intro v hv
  obtain ⟨w, hw⟩ := hg (Submodule.Quotient.mk (⟨v, hv⟩ : V) : ↥V ⧸ U.comap V.subtype)
  have hw0 : w = 0 := Subsingleton.elim _ _
  rw [hw0, map_zero] at hw
  have hmem : (⟨v, hv⟩ : V) ∈ U.comap V.subtype :=
    (Submodule.Quotient.mk_eq_zero (U.comap V.subtype)).1 hw.symm
  exact hmem

namespace FilteredCouple

open ExactCouple

variable (C : FilteredCouple R)

/-! ### Lifting classes of `E²_{0,q}` -/

/-- The image in `H_M(F₂)` of any `x ∈ H_M(F₁)` comes from a class of `E²_{0,q}` (`M = 0 + q`). -/
theorem exists_fibLiftAt_eq_tr (q M : ℕ) (hM : 0 + q = M) (x : C.D 1 M) :
    ∃ e : C.E2 0 q, C.fibLiftAt q M hM e = C.tr (Nat.le_succ 1) M x := by
  subst hM
  exact ⟨cycleClass (C.E2cx 0 q) ⟨C.j 0 (0 + q) x, C.g_E2cx_zero q _⟩, C.fibLift_cycleClass q x⟩

/-! ### Vanishing hypotheses and the filtrations `Qfil`, `Kfib` -/

/-- If the `E²_{a,P-a}` with `1 ≤ a ≤ P - 1` vanish, then `Qfil P a ≤ Qfil P 1` for `1 ≤ a ≤ P`. -/
theorem Qfil_le_Qfil_one (P : ℕ)
    (h : ∀ a b, a + b = P → 1 ≤ a → 1 ≤ b → IsZero (C.E2 a b)) :
    ∀ a, 1 ≤ a → a ≤ P → C.Qfil P a ≤ C.Qfil P 1 := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ a ha ih =>
    intro hle
    have hsq := C.baseEdge_piece' a (P - a) P (by omega) (by omega)
    exact (IsSubquotient.le_of_isZero (h a (P - a) (by omega) ha (by omega)) hsq).trans
      (ih (by omega))

/-- If the `E²_{a,P-a}` with `1 ≤ a ≤ P - 1` vanish, then `Qfil P 1 = ⊤`. -/
theorem Qfil_one_eq_top (P : ℕ) (hP : 1 ≤ P)
    (h : ∀ a b, a + b = P → 1 ≤ a → 1 ≤ b → IsZero (C.E2 a b)) : C.Qfil P 1 = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← C.Qfil_self P]
  exact C.Qfil_le_Qfil_one P h P hP le_rfl

/-- If the `E²_{p,s}` with `p + s = q + 1` and `2 ≤ p ≤ q` vanish, then `Kfib q a = 0` for
`a + 1 ≤ q`. -/
theorem Kfib_eq_bot (q : ℕ)
    (h : ∀ p s, p + s = q + 1 → 2 ≤ p → p ≤ q → IsZero (C.E2 p s)) :
    ∀ a, a + 1 ≤ q → C.Kfib q a = ⊥ := by
  intro a
  induction a with
  | zero => exact fun _ => C.Kfib_zero q
  | succ a ih =>
    intro ha
    have hsq := C.fibreEdge_piece q a (q - 1 - a) (by omega)
    refine eq_bot_iff.2 ?_
    exact (IsSubquotient.le_of_isZero
      (h (a + 2) (q - 1 - a) (by omega) (by omega) (by omega)) hsq).trans (ih (by omega)).le

/-! ### The map `transPhi : E²_{0,n+1} → H_{n+1}(F_{n+2})` -/

/-- The map `E²_{0,n+1} → H_{n+1}(F_{n+2})` induced by `H_{n+1}(F₁) → H_{n+1}(F_{n+2})`. -/
noncomputable def transPhi (n : ℕ) : C.E2 0 (n + 1) ⟶ C.D (n + 1 + 1) (n + 1) :=
  C.fibLiftAt (n + 1) (n + 1) (Nat.zero_add _) ≫ C.tr (show 2 ≤ n + 1 + 1 by omega) (n + 1)

/-- `transPhi` on elements. -/
theorem transPhi_apply (n : ℕ) (e : C.E2 0 (n + 1)) :
    C.transPhi n e =
      C.tr (show 2 ≤ n + 1 + 1 by omega) (n + 1) (C.fibLiftAt (n + 1) (n + 1) (Nat.zero_add _) e) :=
  rfl

/-- The kernel of `transPhi` is `Kfib (n + 1) n`. -/
theorem mem_Kfib_iff_transPhi (n : ℕ) (e : C.E2 0 (n + 1)) :
    e ∈ C.Kfib (n + 1) n ↔ C.transPhi n e = 0 :=
  C.mem_Kfib_iff (n + 1) n (n + 1) (Nat.zero_add _) e

/-- `e` lies in `ker (edgeFib (n+1))` iff its image under `transPhi` dies in `H_{n+1}(F_{n+3})`. -/
theorem mem_Kfib_top_iff_transPhi (n : ℕ) (e : C.E2 0 (n + 1)) :
    e ∈ C.Kfib (n + 1) (n + 1) ↔
      C.tr (Nat.le_succ (n + 1 + 1)) (n + 1) (C.transPhi n e) = 0 := by
  rw [C.mem_Kfib_iff (n + 1) (n + 1) (n + 1) (Nat.zero_add _) e, transPhi_apply, tr_tr_apply]

/-- `transPhi` is injective as soon as the `E²_{p,s}`, `p + s = n + 2`, `2 ≤ p ≤ n + 1`
vanish. -/
theorem transPhi_injective (n : ℕ)
    (hV : ∀ p s, p + s = n + 1 + 1 → 2 ≤ p → p ≤ n + 1 → IsZero (C.E2 p s)) :
    Function.Injective (C.transPhi n).hom := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  have hker : e ∈ C.Kfib (n + 1) n := (C.mem_Kfib_iff_transPhi n e).2 he
  rw [C.Kfib_eq_bot (n + 1) hV n le_rfl] at hker
  exact (Submodule.mem_bot R).1 hker

/-- The image of `transPhi` lies in the image of `H_{n+1}(F₁)`. -/
theorem exists_transPhi_eq (n : ℕ) (e : C.E2 0 (n + 1)) :
    ∃ x : C.D 1 (n + 1), C.transPhi n e = C.tr (show 1 ≤ n + 1 + 1 by omega) (n + 1) x := by
  obtain ⟨x, hx⟩ := C.exists_fibLiftAt_eq (n + 1) (n + 1) (Nat.zero_add _) e
  refine ⟨x, ?_⟩
  rw [transPhi_apply, hx, tr_tr_apply]

/-- If the `E²_{a,b}`, `a + b = n + 1`, `1 ≤ a`, `1 ≤ b` vanish, the image of `κ` lies in the
image of `transPhi`. -/
theorem range_kappa_le_range_transPhi (n : ℕ)
    (hV' : ∀ a b, a + b = n + 1 → 1 ≤ a → 1 ≤ b → IsZero (C.E2 a b)) :
    LinearMap.range (C.kappa (n + 1)).hom ≤ LinearMap.range (C.transPhi n).hom := by
  rintro _ ⟨e', rfl⟩
  have h1 : e' ∈ C.Qfil (n + 1) 1 := by
    rw [C.Qfil_one_eq_top (n + 1) (by omega) hV']
    trivial
  obtain ⟨y, hy⟩ := (C.mem_Qfil (n + 1) 1 e').1 h1
  rw [C.trTo_apply (n + 1) 1 (by omega)] at hy
  obtain ⟨e, he⟩ := C.exists_fibLiftAt_eq_tr (n + 1) (n + 1) (Nat.zero_add _) y
  refine ⟨e, ?_⟩
  rw [transPhi_apply, he, tr_tr_apply]
  exact hy

/-! ### The transgression `E²_{n+2,0} → E²_{0,n+1}` -/

section Transgression

variable (n : ℕ)
  (hV : ∀ p s, p + s = n + 1 + 1 → 2 ≤ p → p ≤ n + 1 → IsZero (C.E2 p s))
  (hV' : ∀ a b, a + b = n + 1 → 1 ≤ a → 1 ≤ b → IsZero (C.E2 a b))

include hV hV'

/-- **The transgression** `E²_{n+2,0} → E²_{0,n+1}`, under the vanishing hypotheses `hV`
(`E²_{p,s} = 0` for `p + s = n + 2`, `2 ≤ p ≤ n + 1`) and `hV'` (`E²_{a,b} = 0` for `a + b = n + 1`,
`1 ≤ a`, `1 ≤ b`). It is the unique map with `transPhi ∘ τ = κ`, where `κ` is the connecting map
`E²_{n+2,0} → H_{n+1}(F_{n+2})` (`kappa`). -/
noncomputable def transgression : C.E2 (n + 1 + 1) 0 ⟶ C.E2 0 (n + 1) :=
  ModuleCat.ofHom
    ((LinearEquiv.ofInjective (C.transPhi n).hom (C.transPhi_injective n hV)).symm.toLinearMap ∘ₗ
      (C.kappa (n + 1)).hom.codRestrict (LinearMap.range (C.transPhi n).hom)
        (fun x => C.range_kappa_le_range_transPhi n hV' ⟨x, rfl⟩))

/-- Defining property of the transgression: `transPhi ∘ τ = κ`. -/
theorem transPhi_transgression (x : C.E2 (n + 1 + 1) 0) :
    C.transPhi n (C.transgression n hV hV' x) = C.kappa (n + 1) x := by
  have h := (LinearEquiv.ofInjective (C.transPhi n).hom
    (C.transPhi_injective n hV)).apply_symm_apply
    ⟨C.kappa (n + 1) x, C.range_kappa_le_range_transPhi n hV' ⟨x, rfl⟩⟩
  exact congrArg Subtype.val h

/-- The transgression of the class of a cycle `z ∈ E¹_{n+2,0}` is characterised by the connecting
map: its image under `transPhi` is `k z ∈ H_{n+1}(F_{n+2})`. -/
theorem transPhi_transgression_cycleClass (z : ↥(LinearMap.ker (C.E2cx (n + 1 + 1) 0).g.hom)) :
    C.transPhi n (C.transgression n hV hV' (cycleClass (C.E2cx (n + 1 + 1) 0) z)) =
      C.k (n + 1 + 1) (n + 1 + 1 + 0) (n + 1) (by omega) z.1 :=
  (C.transPhi_transgression n hV hV' (cycleClass (C.E2cx (n + 1 + 1) 0) z)).trans
    (C.kappa_cycleClass (n + 1) z)

/-- The kernel of the transgression is the image of `edgeBase (n + 2)`: exactness of
`H_{n+2}(X) → E²_{n+2,0} → E²_{0,n+1}`. -/
theorem ker_transgression :
    LinearMap.ker (C.transgression n hV hV').hom =
      LinearMap.range (C.edgeBase (n + 1 + 1)).hom := by
  rw [C.range_edgeBase_succ (n + 1)]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  have hφ := C.transPhi_injective n hV
  constructor
  · intro hx
    have h := C.transPhi_transgression n hV hV' x
    have hx' : C.transgression n hV hV' x = 0 := hx
    rw [hx', map_zero] at h
    exact h.symm
  · intro hx
    apply hφ
    show C.transPhi n (C.transgression n hV hV' x) = (C.transPhi n).hom 0
    rw [C.transPhi_transgression n hV hV' x, map_zero]
    exact hx

/-- The image of the transgression is the kernel of `edgeFib (n + 1)`: exactness of
`E²_{n+2,0} → E²_{0,n+1} → H_{n+1}(X)`. -/
theorem range_transgression :
    LinearMap.range (C.transgression n hV hV').hom = LinearMap.ker (C.edgeFib (n + 1)).hom := by
  rw [← C.Kfib_top (n + 1)]
  ext e
  rw [LinearMap.mem_range, C.mem_Kfib_top_iff_transPhi]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := cycleClass_surjective (C.E2cx (n + 1 + 1) 0) x
    show C.tr (Nat.le_succ (n + 1 + 1)) (n + 1)
      (C.transPhi n (C.transgression n hV hV' (cycleClass (C.E2cx (n + 1 + 1) 0) z))) = 0
    rw [C.transPhi_transgression_cycleClass n hV hV' z]
    exact C.tr_k _ _ _ _ _
  · intro he
    obtain ⟨w, hw⟩ := C.exact_tr (n + 1 + 1) (n + 1 + 1) (n + 1) rfl (C.transPhi n e) he
    obtain ⟨x₁, hx₁⟩ := C.exists_transPhi_eq n e
    have hcyc : (C.E2cx (n + 1 + 1) 0).g w = 0 := by
      show C.d1 (n + 1) 0 w = 0
      rw [d1_apply]
      have hkw : C.k (n + 1 + 1) (n + 1 + 1 + 0) (n + 1) (by omega) w = C.transPhi n e := hw
      rw [hkw, hx₁, ← C.tr_tr_apply (show 1 ≤ n + 1 by omega) (Nat.le_succ (n + 1)) (n + 1) x₁]
      exact C.j_tr (n + 1) (n + 1) _
    refine ⟨cycleClass (C.E2cx (n + 1 + 1) 0) ⟨w, hcyc⟩, ?_⟩
    apply C.transPhi_injective n hV
    show C.transPhi n (C.transgression n hV hV' (cycleClass (C.E2cx (n + 1 + 1) 0) ⟨w, hcyc⟩)) =
      C.transPhi n e
    rw [C.transPhi_transgression_cycleClass n hV hV' ⟨w, hcyc⟩]
    exact hw

end Transgression

end FilteredCouple

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
