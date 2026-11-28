module

public import StableAdams.Topology.Homotopy.Cofibration.Pushout
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Collapse of the double mapping cylinder (`closed-hep-double-cylinder-dcCollapse`)

For `a : A → X` and a closed HEP inclusion `A ⊂ B` of ordinary spaces:

* `cylN a = X ∪_{a, A × 0} (A × I)` and `dcyl a = cylN a ∪_{A × 1} B`, the double mapping cylinder,
  built as two actual ordinary pushouts (`StableAdams.ArithmeticFractureSquare.NDR.Pushout`); `ιX`, `cyl`, `ιB`;
* `pushP a = X ∪_A B`, the ordinary pushout;
* `dcCollapse : dcyl a → pushP a`, `[u, s] ↦ [u]`;
* **`collapseHomotopyEquiv`**: the dcCollapse is an ordinary homotopy equivalence, with inverse built
  from the HEP; both homotopies are fixed on `X` (`homotopy_M_on_X`, `homotopy_P_on_X`), i.e. a
  homotopy equivalence under `X`;
* `isWeak_collapse`: hence the dcCollapse is a weak homotopy equivalence.

No CW structure is assumed.
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B] {A : Set B} (a : C(A, X))

/-- The bottom `A × {0}`. -/
def bot : Set (A × I) := {p | p.2 = 0}

/-- The attaching map of the bottom. -/
def a0 : C(bot (A := A), X) := ⟨fun p => a p.1.1, by fun_prop⟩

/-- `N = X ∪_{A × 0} (A × I)`. -/
abbrev cylN : Type u := Pushout (a0 a)

/-- The attaching map of the top. -/
def a1 : C(A, cylN a) := ⟨fun x => Pushout.inB (a0 a) (x, 1), by fun_prop⟩

/-- **The double mapping cylinder** `M = X ∪_{A × 0} (A × I) ∪_{A × 1} B`. -/
abbrev dcyl : Type u := Pushout (a1 a)

/-- **The ordinary pushout** `P = X ∪_A B`. -/
abbrev pushP : Type u := Pushout a

/-- The inclusion of `X` into `M`. -/
def ιX : C(X, dcyl a) := (Pushout.inX (a1 a)).comp (Pushout.inX (a0 a))

/-- The cylinder coordinates of `M`. -/
def cyl : C(A × I, dcyl a) := (Pushout.inX (a1 a)).comp (Pushout.inB (a0 a))

/-- The inclusion of `B` into `M`. -/
def ιB : C(B, dcyl a) := Pushout.inB (a1 a)

theorem cyl_zero (x : A) : cyl a (x, 0) = ιX a (a x) := by
  change Pushout.inX (a1 a) (Pushout.inB (a0 a) (x, 0)) = Pushout.inX (a1 a) (Pushout.inX (a0 a) (a x))
  rw [show ((x, 0) : A × I) = ((⟨(x, 0), rfl⟩ : bot (A := A)) : A × I) from rfl,
    Pushout.inB_eq_inX (f := a0 a) ⟨(x, 0), rfl⟩]
  rfl

theorem cyl_one (x : A) : cyl a (x, 1) = ιB a x := (Pushout.inB_eq_inX (f := a1 a) x).symm

/-- **The dcCollapse** `M → P`, `[u, s] ↦ [u]`. -/
def dcCollapseN : C(cylN a, pushP a) :=
  ⟨Pushout.desc (fun p : A × I => Pushout.inB a p.1) (Pushout.inX a) fun p => by
      obtain ⟨⟨x, t⟩, ht⟩ := p
      exact Pushout.inB_eq_inX (f := a) x,
    Pushout.continuous_of ((Pushout.inB a).continuous.comp (continuous_subtype_val.comp continuous_fst))
      (Pushout.inX a).continuous⟩

/-- The dcCollapse `M → P`. -/
def dcCollapse : C(dcyl a, pushP a) :=
  ⟨Pushout.desc (Pushout.inB a) (dcCollapseN a) fun x => rfl,
    Pushout.continuous_of (Pushout.inB a).continuous (dcCollapseN a).continuous⟩

theorem collapse_ιX (x : X) : dcCollapse a (ιX a x) = Pushout.inX a x := rfl

theorem collapse_cyl (p : A × I) : dcCollapse a (cyl a p) = Pushout.inB a p.1 := rfl

theorem collapse_ιB (b : B) : dcCollapse a (ιB a b) = Pushout.inB a b := rfl

variable (hA : IsClosedHEP.{u} A)
include hA

/-- The HEP extension `h : B × I → M` of `[u, 1 - t]` starting at `ιB`. -/
theorem exists_ext :
    ∃ G : C(B × I, dcyl a), (∀ b, G (b, 0) = ιB a b) ∧ ∀ (x : A) t, G (x.1, t) = cyl a (x, σ t) := by
  obtain ⟨G, hG0, hG⟩ := hA.2 (dcyl a) (ιB a) ⟨fun p => cyl a (p.1, σ p.2), by fun_prop⟩
    fun x => by
      change cyl a (x, σ 0) = ιB a x
      rw [unitInterval.symm_zero, cyl_one]
  exact ⟨G, hG0, fun x t => hG x t⟩

/-- The HEP extension. -/
def ext : C(B × I, dcyl a) := (exists_ext a hA).choose

theorem ext_zero (b : B) : ext a hA (b, 0) = ιB a b := (exists_ext a hA).choose_spec.1 b

theorem ext_A (x : A) (t : I) : ext a hA (x.1, t) = cyl a (x, σ t) :=
  (exists_ext a hA).choose_spec.2 x t

/-- The homotopy inverse `P → M`. -/
def collapseInv : C(pushP a, dcyl a) :=
  ⟨Pushout.desc (fun b => ext a hA (b, 1)) (ιX a) fun x => by
      rw [ext_A, unitInterval.symm_one, cyl_zero],
    Pushout.continuous_of ((ext a hA).continuous.comp (continuous_id.prodMk continuous_const))
      (ιX a).continuous⟩

/-- The homotopy `1_P ≃ c ∘ r` on points. -/
def homPFun (q : pushP a × I) : pushP a :=
  Pushout.desc (fun b => dcCollapse a (ext a hA (b, q.2))) (Pushout.inX a) (fun x => by
    rw [ext_A, collapse_cyl]
    exact Pushout.inB_eq_inX x) q.1

theorem continuous_homPFun : Continuous (homPFun a hA) :=
  Pushout.continuous_prod_of ((dcCollapse a).continuous.comp (ext a hA).continuous)
    ((Pushout.inX a).continuous.comp continuous_fst)

/-- The homotopy `1_M ≃ r ∘ c` on points. -/
def homMFun (q : dcyl a × I) : dcyl a :=
  Pushout.desc (fun b => ext a hA (b, q.2))
    (Pushout.desc (fun p : A × I => cyl a (p.1, ⟨(1 - (q.2 : ℝ)) * p.2, by
        have := q.2.2.1; have := q.2.2.2; have := p.2.2.1; have := p.2.2.2
        nlinarith, by
        have := q.2.2.1; have := q.2.2.2; have := p.2.2.1; have := p.2.2.2
        nlinarith⟩))
      (ιX a) (fun p => by
        obtain ⟨⟨x, s⟩, hs⟩ := p
        change s = 0 at hs
        subst hs
        simp only [Icc.coe_zero, mul_zero]
        exact cyl_zero a x))
    (fun x => by
      change ext a hA (x.1, q.2) = cyl a (x, _)
      rw [ext_A]
      congr 2
      apply Subtype.ext
      simp [unitInterval.coe_symm_eq]) q.1

theorem continuous_homMFun : Continuous (homMFun a hA) := by
  refine Pushout.continuous_prod_of (ext a hA).continuous ?_
  refine Pushout.continuous_prod_of ?_ ((ιX a).continuous.comp continuous_fst)
  refine (cyl a).continuous.comp ((continuous_fst.comp continuous_fst).prodMk ?_)
  exact Continuous.subtype_mk ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))) _

/-- **The dcCollapse is an ordinary homotopy equivalence.** -/
def collapseHomotopyEquiv : ContinuousMap.HomotopyEquiv (dcyl a) (pushP a) where
  toFun := dcCollapse a
  invFun := collapseInv a hA
  left_inv := ⟨({
    toFun := fun q => homMFun a hA (q.2, q.1)
    continuous_toFun := (continuous_homMFun a hA).comp continuous_swap
    map_zero_left := fun m => by
      induction m using Pushout.ind with
      | hB b => exact ext_zero a hA b
      | hX n =>
        induction n using Pushout.ind with
        | hB p =>
          change cyl a (p.1, _) = cyl a p
          congr 2
          apply Subtype.ext; simp
        | hX x => rfl
    map_one_left := fun m => by
      induction m using Pushout.ind with
      | hB b => rfl
      | hX n =>
        induction n using Pushout.ind with
        | hB p =>
          change cyl a (p.1, _) = ext a hA (p.1.1, 1)
          rw [ext_A, unitInterval.symm_one]
          congr 2
          apply Subtype.ext; simp
        | hX x => rfl } : ContinuousMap.Homotopy (ContinuousMap.id _)
          ((collapseInv a hA).comp (dcCollapse a))).symm⟩
  right_inv := ⟨({
    toFun := fun q => homPFun a hA (q.2, q.1)
    continuous_toFun := (continuous_homPFun a hA).comp continuous_swap
    map_zero_left := fun p => by
      induction p using Pushout.ind with
      | hB b =>
        change dcCollapse a (ext a hA (b, 0)) = _
        rw [ext_zero]; rfl
      | hX x => rfl
    map_one_left := fun p => by
      induction p using Pushout.ind with
      | hB b => rfl
      | hX x => rfl } : ContinuousMap.Homotopy (ContinuousMap.id _)
          ((dcCollapse a).comp (collapseInv a hA))).symm⟩

theorem collapseHomotopyEquiv_toFun :
    (collapseHomotopyEquiv a hA).toFun = dcCollapse a := rfl

/-- The homotopy on `M` is fixed on `X`. -/
theorem homotopy_M_on_X (x : X) (t : I) : homMFun a hA (ιX a x, t) = ιX a x := rfl

/-- The homotopy on `P` is fixed on `X`. -/
theorem homotopy_P_on_X (x : X) (t : I) : homPFun a hA (Pushout.inX a x, t) = Pushout.inX a x := rfl

theorem collapseInv_inX (x : X) : collapseInv a hA (Pushout.inX a x) = ιX a x := rfl

/-- **The dcCollapse is a weak homotopy equivalence.** -/
theorem isWeak_collapse : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (dcCollapse a) :=
  isWeak_of_homotopyEquiv (collapseHomotopyEquiv a hA)

end StableAdams.SimplicialSpaceRealization
