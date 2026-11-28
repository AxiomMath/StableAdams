module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Ordinary sequential telescopes

`T(X) = (∐ₙ Xₙ × I) / ((n, x, 1) ∼ (n + 1, uₙ x, 0))` with the quotient topology,
`iₙ x = [n, x, 0]`, `vₙ (x, s) = [n, x, s]`, height `n + s`, finite prefixes `Tₙ`, and the
comparison `q : T(X) → X_∞` for an increasing union.
-/

open unitInterval

universe u

namespace StableAdams.ArithmeticFractureSquare.Telescope

variable (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- The gluing relation `(n, x, 1) ∼ (n + 1, uₙ x, 0)`. -/
inductive Rel : (Σ n, X n × I) → (Σ n, X n × I) → Prop
  | glue (n : ℕ) (x : X n) : Rel ⟨n, x, 1⟩ ⟨n + 1, f n x, 0⟩

/-- The ordinary telescope, with the quotient topology. -/
def Tel : Type u := Quot (Rel X f)

instance : TopologicalSpace (Tel X f) := inferInstanceAs (TopologicalSpace (Quot (Rel X f)))

variable {X f}

/-- `vₙ (x, s) = [n, x, s]`. -/
def strip (n : ℕ) : C(X n × I, Tel X f) :=
  ⟨fun p => Quot.mk _ ⟨n, p⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

/-- `iₙ x = [n, x, 0]`. -/
def incl (n : ℕ) : C(X n, Tel X f) :=
  (strip n).comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩

@[simp] theorem incl_apply (n : ℕ) (x : X n) : incl (f := f) n x = strip n (x, 0) := rfl

/-- `vₙ(x, 1) = iₙ₊₁(uₙ x)`, as an equality of points. -/
theorem strip_one (n : ℕ) (x : X n) : strip (f := f) n (x, 1) = incl (n + 1) (f n x) :=
  Quot.sound (Rel.glue n x)

theorem isQuotientMap_mk : Topology.IsQuotientMap (Quot.mk (Rel X f)) := isQuotientMap_quot_mk

/-- Continuity out of the telescope is tested strip by strip. -/
theorem continuous_lift {Z : Type*} [TopologicalSpace Z] (g : ∀ n, C(X n × I, Z))
    (hg : ∀ n x, g n (x, 1) = g (n + 1) (f n x, 0)) :
    Continuous (Quot.lift (fun p : Σ n, X n × I => g p.1 p.2) (by
      rintro _ _ ⟨n, x⟩; exact hg n x) : Tel X f → Z) :=
  continuous_quot_lift _ (continuous_sigma fun n => (g n).continuous)

/-- The height `n + s`. -/
def height : C(Tel X f, ℝ) :=
  ⟨Quot.lift (fun p : Σ n, X n × I => (p.1 : ℝ) + p.2.2) (by
    rintro _ _ ⟨n, x⟩
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, Nat.cast_succ, add_zero]),
    continuous_quot_lift _ (continuous_sigma fun n =>
      (by fun_prop : Continuous fun a : X n × I => (n : ℝ) + (a.2 : ℝ)))⟩

@[simp] theorem height_strip (n : ℕ) (x : X n) (s : I) :
    height (strip (f := f) n (x, s)) = n + s := rfl

/-! ### Finite prefixes -/

variable (X f) in
/-- The gluing relation for the prefix `Tₙ`: the first `n` strips and the last copy `Xₙ`. -/
inductive PrefixRel (n : ℕ) : ((Σ k : Fin n, X k × I) ⊕ X n) → ((Σ k : Fin n, X k × I) ⊕ X n) → Prop
  | glue (k : ℕ) (hk : k + 1 < n) (x : X k) :
      PrefixRel n (Sum.inl ⟨⟨k, by omega⟩, x, 1⟩) (Sum.inl ⟨⟨k + 1, hk⟩, f k x, 0⟩)
  | last (k : ℕ) (hk : k + 1 = n) (x : X k) :
      PrefixRel n (Sum.inl ⟨⟨k, by omega⟩, x, 1⟩) (Sum.inr (hk ▸ f k x))

variable (X f) in
/-- The finite prefix `Tₙ`. -/
def Prefix (n : ℕ) : Type u := Quot (PrefixRel X f n)

instance (n : ℕ) : TopologicalSpace (Prefix X f n) :=
  inferInstanceAs (TopologicalSpace (Quot (PrefixRel X f n)))

/-- The map `Tₙ → T(X)`, including the last copy as `iₙ(Xₙ)` at height `n`. -/
def prefixIncl (n : ℕ) : C(Prefix X f n, Tel X f) :=
  ⟨Quot.lift (Sum.elim (fun p => strip p.1 p.2) (incl n)) (by
    rintro _ _ (⟨k, hk, x⟩ | ⟨k, hk, x⟩)
    · exact strip_one k x
    · subst hk; exact strip_one k x),
    continuous_quot_lift _ (Continuous.sumElim (continuous_sigma fun k => (strip k).continuous)
      (incl n).continuous)⟩

theorem height_prefixIncl_last (n : ℕ) (x : X n) :
    height (prefixIncl (f := f) n (Quot.mk _ (Sum.inr x))) = n := by
  change (n : ℝ) + ((0 : I) : ℝ) = n
  simp

/-! ### The comparison with an increasing union -/

section Union

variable {Y : Type u} (S : ℕ → Set Y) [∀ n, TopologicalSpace (S n)] (hS : Monotone S)
  (hcont : ∀ n : ℕ, Continuous (Set.inclusion (hS (Nat.le_succ n))))

/-- `X_∞ = ⋃ₙ Xₙ`, to be given the weak final topology. -/
def Union : Type u := ⋃ n, S n

/-- The inclusion `Xₙ → X_∞`. -/
def toUnionOf (n : ℕ) (x : S n) : Union S := ⟨x.1, Set.mem_iUnion.mpr ⟨n, x.2⟩⟩

/-- The weak final topology along the inclusions `Xₙ → X_∞`. -/
instance : TopologicalSpace (Union S) :=
  ⨆ n, TopologicalSpace.coinduced (toUnionOf S n) inferInstance

theorem continuous_toUnionOf (n : ℕ) : Continuous (toUnionOf S n) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun n => TopologicalSpace.coinduced
    (toUnionOf S n) inferInstance) n)

/-- The sequence of inclusions as telescope data. -/
def inclusions : ∀ n, C(S n, S (n + 1)) := fun n => ⟨Set.inclusion (hS (Nat.le_succ n)), hcont n⟩

/-- `q : T(X) → X_∞`, `q[n, x, s] = x`. -/
def toUnion : C(Tel (fun n => S n) (inclusions S hS hcont), Union S) :=
  ⟨Quot.lift (fun p : Σ n, S n × I => toUnionOf S p.1 p.2.1) (by rintro _ _ ⟨n, x⟩; rfl),
    continuous_quot_lift _ (continuous_sigma fun n => (continuous_toUnionOf S n).comp continuous_fst)⟩

theorem toUnion_strip (n : ℕ) (x : S n) (s : I) :
    toUnion S hS hcont (strip n (x, s)) = toUnionOf S n x := rfl

end Union

/-! ### Based homotopy equivalences -/

/-- A based homotopy equivalence: a based inverse and two based homotopies. -/
structure BasedHomotopyEquiv (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] (a₀ : A)
    (b₀ : B) where
  toFun : C(A, B)
  invFun : C(B, A)
  map_base : toFun a₀ = b₀
  inv_map_base : invFun b₀ = a₀
  left : ContinuousMap.HomotopyRel (invFun.comp toFun) (ContinuousMap.id A) {a₀}
  right : ContinuousMap.HomotopyRel (toFun.comp invFun) (ContinuousMap.id B) {b₀}

/-- For a based sequence, the telescope basepoint is `i₀(x₀)` (not the basepoint ray). -/
def basepoint (x₀ : X 0) : Tel X f := incl 0 x₀

/-- Pointed Hausdorff CW homotopy type: a based homotopy equivalence with a pointed Hausdorff
space carrying a CW structure on the whole space. -/
def HasPointedCWType (A : Type u) [TopologicalSpace A] (a₀ : A) : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B) (_ : T2Space B)
    (_ : Topology.CWComplex (Set.univ : Set B)) (b₀ : B), Nonempty (BasedHomotopyEquiv A B a₀ b₀)

end StableAdams.ArithmeticFractureSquare.Telescope
