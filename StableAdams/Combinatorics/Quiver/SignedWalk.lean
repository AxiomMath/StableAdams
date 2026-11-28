module

public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Signed walks and the reduced-walk cover of a quiver

For a quiver `G` on `V : Type u` with generating edges in `Type v`:

* `Letter a b`: a signed letter, a generating edge with sign `+` (`pos e : a → b` for
  `e : a ⟶ b`) or `-` (`neg e : b → a`, endpoints reversed);
* `Walk x y`: a finite composable list of letters;
* `Reduced`: adjacent letters are never the same edge with opposite signs (`IsInv`);
* `red`: read a walk from left to right, deleting the last stored letter when the new letter is its
  inverse, and otherwise appending the new letter (`push`); its value is reduced (`reduced_red`);
* `Cover x`: the quiver whose vertices are reduced walks starting at `x` and whose generating edges
  are `(p, e) : p → red (p e⁺)` for generating edges `e` with source the endpoint of `p`;
  `proj x : Cover x ⥤q V` sends a vertex to its endpoint and `(p, e)` to `e`; the root is the empty
  walk;
* `IsOrientedTree`: an orientation of a simple undirected tree: no loops, no two distinct
  generating edges with the same unordered endpoint pair (multiplicities are not discarded), and
  the underlying undirected graph is connected and acyclic.

Objects and generators may live in different universes; all walk types use their maximum. No tree,
localization or lifting assertion is made here.
-/

open Quiver

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath

variable {V : Type u} [Quiver.{v} V]

/-- A signed letter: a generating edge with a sign; a negative letter reverses the endpoints. -/
inductive Letter : V → V → Type (max u v)
  /-- The positive letter `e⁺ : a → b`. -/
  | pos {a b : V} (e : a ⟶ b) : Letter a b
  /-- The negative letter `e⁻ : b → a`. -/
  | neg {a b : V} (e : a ⟶ b) : Letter b a

/-- The inverse letter: the same edge with the opposite sign. -/
def Letter.inv : {a b : V} → Letter a b → Letter b a
  | _, _, .pos e => .neg e
  | _, _, .neg e => .pos e

/-- `l₂` is the inverse of `l₁`: the same edge with the opposite sign (in particular `l₂` ends
where `l₁` starts). -/
def IsInv {a b c : V} (l₁ : Letter a b) (l₂ : Letter b c) : Prop :=
  ∃ h : c = a, (h ▸ l₂ : Letter b a) = l₁.inv

lemma IsInv.eq {a b c : V} {l₁ : Letter a b} {l₂ : Letter b c} (h : IsInv l₁ l₂) : c = a := h.1

lemma isInv_inv {a b : V} (l : Letter a b) : IsInv l l.inv := ⟨rfl, rfl⟩

variable (V) in
/-- A signed walk from `x`: a finite composable list of signed letters. -/
inductive Walk (x : V) : V → Type (max u v)
  /-- The empty walk. -/
  | nil : Walk x x
  /-- Append a letter. -/
  | cons {b c : V} : Walk x b → Letter b c → Walk x c

/-- Transport of a walk along an equality of endpoints. -/
def Walk.cast {x y y' : V} (h : y = y') (p : Walk V x y) : Walk V x y' := h ▸ p

@[simp] lemma Walk.cast_rfl {x y : V} (p : Walk V x y) : p.cast rfl = p := rfl

/-- The last letter of `p` is not inverted by `l`. -/
def LastOK {x b c : V} : Walk V x b → Letter b c → Prop
  | .nil, _ => True
  | .cons _ l₁, l₂ => ¬ IsInv l₁ l₂

/-- A reduced walk: adjacent letters are never the same edge with opposite signs. -/
def Reduced {x : V} : {y : V} → Walk V x y → Prop
  | _, .nil => True
  | _, .cons p l => Reduced p ∧ LastOK p l

open Classical in
/-- One step of `red`: delete the last stored letter if the new letter is its inverse, otherwise
append the new letter. -/
noncomputable def push {x : V} : {b c : V} → Walk V x b → Letter b c → Walk V x c
  | _, _, .nil, l => Walk.nil.cons l
  | _, _, .cons q l', l => if h : IsInv l' l then q.cast h.eq.symm else (q.cons l').cons l

open Classical in
lemma push_cons {x a b c : V} (q : Walk V x a) (l' : Letter a b) (l : Letter b c) :
    push (q.cons l') l = if h : IsInv l' l then q.cast h.eq.symm else (q.cons l').cons l := rfl

/-- **The reduction of a walk**, read from left to right. -/
noncomputable def red {x : V} : {y : V} → Walk V x y → Walk V x y
  | _, .nil => .nil
  | _, .cons p l => push (red p) l

lemma reduced_cast {x y y' : V} (p : Walk V x y) (h : y = y') (hp : Reduced p) :
    Reduced (p.cast h) := by
  subst h
  exact hp

lemma reduced_push {x b c : V} {q : Walk V x b} (hq : Reduced q) (l : Letter b c) :
    Reduced (push q l) := by
  cases q with
  | nil => exact ⟨trivial, trivial⟩
  | cons q l' =>
    rw [push_cons]
    split_ifs with h
    · exact reduced_cast _ _ hq.1
    · exact ⟨hq, h⟩

/-- **`red` produces reduced walks.** -/
theorem reduced_red {x : V} : ∀ {y : V} (p : Walk V x y), Reduced (red p)
  | _, .nil => trivial
  | _, .cons p l => reduced_push (reduced_red p) l

/-- A reduced walk is fixed by `red`. -/
theorem red_of_reduced {x : V} : ∀ {y : V} (p : Walk V x y), Reduced p → red p = p
  | _, .nil, _ => rfl
  | _, .cons p l, h => by
    change push (red p) l = p.cons l
    rw [red_of_reduced p h.1]
    cases p with
    | nil => rfl
    | cons q l' =>
      rw [push_cons, dite_eq_right h.2]

/-! ### The cover -/

variable (V) in
/-- The vertices of the cover at `x`: reduced walks starting at `x`. -/
def Cover (x : V) : Type (max u v) := {w : Σ y : V, Walk V x y // Reduced w.2}

namespace Cover

variable {x : V}

/-- The endpoint of a vertex of the cover. -/
def endpt (P : Cover V x) : V := P.1.1

/-- The chosen root: the empty walk. -/
def root (x : V) : Cover V x := ⟨⟨x, .nil⟩, trivial⟩

/-- The target `red (p e⁺)` of the edge `(p, e)`. -/
noncomputable def tgt (P : Cover V x) {z : V} (e : P.endpt ⟶ z) : Cover V x :=
  ⟨⟨z, red (P.1.2.cons (Letter.pos e))⟩, reduced_red _⟩

/-- The generating edges `(p, e) : p → red (p e⁺)`. -/
structure Edge (P Q : Cover V x) where
  /-- The target of the generating edge of `G`. -/
  z : V
  /-- A generating edge of `G` with source the endpoint of `p`. -/
  e : P.endpt ⟶ z
  /-- The target vertex is `red (p e⁺)`. -/
  tgt_eq : tgt P e = Q

instance : Quiver.{max u v} (Cover V x) where
  Hom P Q := Edge P Q

lemma z_eq {P Q : Cover V x} (f : P ⟶ Q) : f.z = Q.endpt := congrArg (fun R => R.1.1) f.tgt_eq

/-- **The projection** `Cover x ⥤q G`: a vertex goes to its endpoint, `(p, e)` to `e`. -/
def proj (x : V) : Cover V x ⥤q V where
  obj P := P.endpt
  map f := Quiver.Hom.cast rfl (z_eq f) f.e

lemma proj_map {P Q : Cover V x} (f : P ⟶ Q) : HEq ((proj x).map f) f.e :=
  Quiver.Hom.cast_heq (U := V) rfl (z_eq f) f.e

end Cover

/-! ### Oriented trees -/

variable (V) in
/-- The underlying undirected simple graph of a quiver. -/
def undirected : SimpleGraph V where
  Adj a b := a ≠ b ∧ (Nonempty (a ⟶ b) ∨ Nonempty (b ⟶ a))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable (V) in
/-- **An oriented tree quiver**: an orientation of a simple undirected tree. Its generating edges
have no loops, no two distinct generating edges have the same unordered endpoint pair, and the
underlying undirected graph is connected and acyclic. -/
structure IsOrientedTree : Prop where
  no_loops : ∀ (a : V) (_ : a ⟶ a), False
  no_parallel : ∀ (a b : V) (e e' : a ⟶ b), e = e'
  no_antiparallel : ∀ (a b : V) (_ : a ⟶ b) (_ : b ⟶ a), False
  isTree : (undirected V).IsTree

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath
