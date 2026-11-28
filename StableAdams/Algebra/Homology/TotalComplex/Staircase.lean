module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The total complex of a system of double complexes

Let `J` be a category and `X j p q` (`j : J`, `p q : ℕ`) abelian groups with commuting
differentials `dh : X j p q →+ X j (p + 1) q` and `dv : X j p q →+ X j p (q + 1)`, together with
restrictions `res f : X j p q →+ X j' p q` along `f : j' ⟶ j`, compatible with both differentials and
with composition. The total complex is `Tot j n = ∀ (p, q) with p + q = n, X j p q`, with
`δ = dh + (-1)^p dv`.

* `δT`, `resT`: the total differential and the restriction of total cochains;
* `δT_δT`: `δ ∘ δ = 0`;
* `resT_δT`, `resT_comp`: restriction commutes with `δ` and is compatible with composition.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace Diag

namespace Staircase

/-- Pairs of total degree `n`. -/
abbrev AD (n : ℕ) : Type := {pq : ℕ × ℕ // pq.1 + pq.2 = n}

instance (n : ℕ) : DecidableEq (AD n) := inferInstance

variable {J : Type*} [Category J] (X : J → ℕ → ℕ → Type*) [∀ j p q, AddCommGroup (X j p q)]

/-- **The total complex.** -/
abbrev Tot (j : J) (n : ℕ) : Type _ := ∀ pq : AD n, X j pq.1.1 pq.1.2

variable {X}
variable (dh : ∀ j p q, X j p q →+ X j (p + 1) q) (dv : ∀ j p q, X j p q →+ X j p (q + 1))

/-- The horizontal contribution to the total differential. -/
def hc {j : J} {n : ℕ} (ψ : Tot X j n) : (p q : ℕ) → p + q = n + 1 → X j p q
  | 0, _, _ => 0
  | p + 1, q, h => dh j p q (ψ ⟨(p, q), by omega⟩)

/-- The vertical contribution to the total differential. -/
def vc {j : J} {n : ℕ} (ψ : Tot X j n) : (p q : ℕ) → p + q = n + 1 → X j p q
  | _, 0, _ => 0
  | p, q + 1, h => dv j p q (ψ ⟨(p, q), by omega⟩)

/-- **The total differential.** -/
def δT (j : J) (n : ℕ) : Tot X j n →+ Tot X j (n + 1) where
  toFun ψ pq := hc dh ψ pq.1.1 pq.1.2 pq.2 + ((-1 : ℤ) ^ pq.1.1) • vc dv ψ pq.1.1 pq.1.2 pq.2
  map_zero' := by
    funext ⟨⟨p, q⟩, h⟩
    rcases p with _ | p <;> rcases q with _ | q <;> simp [hc, vc]
  map_add' ψ ψ' := by
    funext ⟨⟨p, q⟩, h⟩
    rcases p with _ | p <;> rcases q with _ | q <;> simp [hc, vc, smul_add] <;> abel

variable (res : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), X j p q →+ X j' p q)

/-- Restriction of total cochains. -/
def resT {j j' : J} (f : j' ⟶ j) (n : ℕ) : Tot X j n →+ Tot X j' n where
  toFun ψ pq := res f pq.1.1 pq.1.2 (ψ pq)
  map_zero' := by funext pq; simp
  map_add' ψ ψ' := by funext pq; simp

variable {dh dv res}
variable (hres_dh : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    res f (p + 1) q (dh j p q x) = dh j' p q (res f p q x))
  (hres_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    res f p (q + 1) (dv j p q x) = dv j' p q (res f p q x))
  (hres_comp : ∀ {j j' j'' : J} (g : j'' ⟶ j') (f : j' ⟶ j) p q (x : X j p q),
    res (g ≫ f) p q x = res g p q (res f p q x))

include hres_dh hres_dv in
lemma resT_δT {j j' : J} (f : j' ⟶ j) (n : ℕ) (ψ : Tot X j n) :
    resT res f (n + 1) (δT dh dv j n ψ) = δT dh dv j' n (resT res f n ψ) := by
  funext ⟨⟨p, q⟩, h⟩
  simp only [resT, δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zsmul]
  rcases p with _ | p <;> rcases q with _ | q <;> simp [hc, vc, hres_dh, hres_dv]

include hres_comp in
lemma resT_comp {j j' j'' : J} (g : j'' ⟶ j') (f : j' ⟶ j) (n : ℕ) (ψ : Tot X j n) :
    resT res (g ≫ f) n ψ = resT res g n (resT res f n ψ) := by
  funext pq
  exact hres_comp g f _ _ _

/-- A cochain supported at a single position. -/
abbrev place {j : J} {n : ℕ} (pq : AD n) (w : X j pq.1.1 pq.1.2) : Tot X j n := Pi.single pq w

variable (dh dv res)

variable {dh dv res}

variable (hdh : ∀ j p q (x : X j p q), dh j (p + 1) q (dh j p q x) = 0)
  (hdv : ∀ j p q (x : X j p q), dv j p (q + 1) (dv j p q x) = 0)
  (hcomm : ∀ j p q (x : X j p q), dh j p (q + 1) (dv j p q x) = dv j (p + 1) q (dh j p q x))

include hdh hdv hcomm in
/-- **The total differential squares to zero.** -/
theorem δT_δT {j : J} {n : ℕ} (ψ : Tot X j n) : δT dh dv j (n + 1) (δT dh dv j n ψ) = 0 := by
  funext ⟨⟨p, q⟩, h⟩
  simp only [δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;>
    simp [hc, vc, map_add, map_zsmul, hdh, hdv, hcomm, pow_succ] <;> omega

end Staircase

end Diag

end StableAdams.EtaleHomotopyType
