module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Path
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Ordinary path fibers, relative homotopy data, and double mapping cylinders
-/

open unitInterval

universe u v w

namespace StableAdams.ArithmeticFractureSquare.PathModels

variable {P : Type*} {X : Type*} {Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- A parameterized path family: a continuous evaluation `P × I → Y` with endpoint functions. -/
structure PathFamily (P Y : Type*) [TopologicalSpace P] [TopologicalSpace Y]
    (y₀ y₁ : P → Y) where
  /-- the evaluation -/
  ev : C(P × I, Y)
  source : ∀ p, ev (p, 0) = y₀ p
  target : ∀ p, ev (p, 1) = y₁ p

/-- A homotopy of path families fixing the endpoints for every homotopy parameter. -/
structure PathFamilyHomotopy {y₀ y₁ : P → Y} (α β : PathFamily P Y y₀ y₁) where
  /-- the evaluation `P × I × I → Y` (path parameter first, homotopy parameter second) -/
  ev : C(P × I × I, Y)
  start : ∀ p t, ev (p, t, 0) = α.ev (p, t)
  finish : ∀ p t, ev (p, t, 1) = β.ev (p, t)
  source : ∀ p s, ev (p, 0, s) = y₀ p
  target : ∀ p s, ev (p, 1, s) = y₁ p

/-- Reversal `ᾱ(t) = α(1 - t)`. -/
def reverse (α : C(I, Y)) : C(I, Y) := α.comp ⟨σ, continuous_symm⟩

/-- Half-interval concatenation `α * β`, traversing `α` first. -/
noncomputable def concat {y : Y} (α β : C(I, Y)) (h : α 1 = y) (h' : β 0 = y) : C(I, Y) :=
  (Path.trans ⟨α, rfl, h⟩ ⟨β, h', rfl⟩ : C(I, Y))

/-- The ordinary endpoint fiber `P(f; y₀) = {(x, γ) : γ(0) = f x, γ(1) = y₀}`. -/
def pathFiber (f : C(X, Y)) (y₀ : Y) : Set (X × C(I, Y)) :=
  {p | p.2 0 = f p.1 ∧ p.2 1 = y₀}

/-- The chosen point `(x₀, const_{y₀})` when `f x₀ = y₀`. -/
def pathFiberBase (f : C(X, Y)) {x₀ : X} {y₀ : Y} (h : f x₀ = y₀) : pathFiber f y₀ :=
  ⟨(x₀, ContinuousMap.const I y₀), h.symm, rfl⟩

/-- Actual homotopy-equivalence data, oriented from composites to identities. -/
structure HtpyEquivData (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] where
  e : C(A, B)
  c : C(B, A)
  η : ContinuousMap.Homotopy (c.comp e) (ContinuousMap.id A)
  ε : ContinuousMap.Homotopy (e.comp c) (ContinuousMap.id B)

/-- Relative data on `A₀ ⊆ A`, `B₀ ⊆ B`: the maps preserve the subspaces and both homotopies are
constant there. Based data are the case `A₀ = {a₀}`, `B₀ = {b₀}`. -/
structure RelHtpyEquivData (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    (A₀ : Set A) (B₀ : Set B) extends HtpyEquivData A B where
  e_mem : ∀ a ∈ A₀, e a ∈ B₀
  c_mem : ∀ b ∈ B₀, c b ∈ A₀
  η_const : ∀ a ∈ A₀, ∀ t, η (t, a) = a
  ε_const : ∀ b ∈ B₀, ∀ t, ε (t, b) = b

/-- Based homotopy-equivalence data. -/
abbrev BasedHtpyEquivData (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] (a₀ : A)
    (b₀ : B) := RelHtpyEquivData A B {a₀} {b₀}

/-! ### Double mapping cylinders -/

section Cylinder

variable {A : Type*} {B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- The generating relation `(z, 0) ∼ a z`, `(z, 1) ∼ i z`. -/
inductive CylRel (a : C(A, X)) (i : C(A, B)) : (X ⊕ (A × I) ⊕ B) → (X ⊕ (A × I) ⊕ B) → Prop
  | bot (z : A) : CylRel a i (Sum.inr (Sum.inl (z, 0))) (Sum.inl (a z))
  | top (z : A) : CylRel a i (Sum.inr (Sum.inl (z, 1))) (Sum.inr (Sum.inr (i z)))

/-- The unreduced double mapping cylinder `M(a, i)` with the ordinary quotient topology. -/
def Cyl (a : C(A, X)) (i : C(A, B)) : Type _ := Quot (CylRel a i)

instance (a : C(A, X)) (i : C(A, B)) : TopologicalSpace (Cyl a i) :=
  inferInstanceAs (TopologicalSpace (Quot (CylRel a i)))

variable (a : C(A, X)) (i : C(A, B))

/-- `j_X`. -/
def jX : C(X, Cyl a i) := ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- `j_B`. -/
def jB : C(B, Cyl a i) :=
  ⟨fun b => Quot.mk _ (Sum.inr (Sum.inr b)), continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

/-- The cylinder coordinate `[z, s]`. -/
def cyl : C(A × I, Cyl a i) :=
  ⟨fun p => Quot.mk _ (Sum.inr (Sum.inl p)), continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

/-- The reduced relation: additionally `j_X(x₀) ∼ [z₀, s] ∼ j_B(b₀)` for all `s`. -/
inductive RedCylRel (a : C(A, X)) (i : C(A, B)) (z₀ : A) :
    (X ⊕ (A × I) ⊕ B) → (X ⊕ (A × I) ⊕ B) → Prop
  | cyl {p q} : CylRel a i p q → RedCylRel a i z₀ p q
  | track (s : I) : RedCylRel a i z₀ (Sum.inr (Sum.inl (z₀, s))) (Sum.inl (a z₀))
  | far : RedCylRel a i z₀ (Sum.inr (Sum.inr (i z₀))) (Sum.inl (a z₀))

/-- The reduced double mapping cylinder (based `A, X, B` with `a, i` based; basepoint `z₀`). -/
def RedCyl (z₀ : A) : Type _ := Quot (RedCylRel a i z₀)

instance (z₀ : A) : TopologicalSpace (RedCyl a i z₀) :=
  inferInstanceAs (TopologicalSpace (Quot (RedCylRel a i z₀)))

/-- Its basepoint, the common class of `j_X(x₀) = [z₀, s] = j_B(b₀)`. -/
def RedCyl.base (z₀ : A) : RedCyl a i z₀ := Quot.mk _ (Sum.inl (a z₀))

theorem RedCyl.track_eq (z₀ : A) (s : I) :
    (Quot.mk _ (Sum.inr (Sum.inl (z₀, s))) : RedCyl a i z₀) = RedCyl.base a i z₀ :=
  Quot.sound (RedCylRel.track s)

theorem RedCyl.far_eq (z₀ : A) :
    (Quot.mk _ (Sum.inr (Sum.inr (i z₀))) : RedCyl a i z₀) = RedCyl.base a i z₀ :=
  Quot.sound RedCylRel.far

/-- The map from the unreduced to the reduced cylinder. -/
def Cyl.toRed (z₀ : A) : C(Cyl a i, RedCyl a i z₀) :=
  ⟨Quot.lift (Quot.mk _) fun _ _ h => Quot.sound (RedCylRel.cyl h),
    continuous_quot_lift _ continuous_quot_mk⟩

end Cylinder

end StableAdams.ArithmeticFractureSquare.PathModels
