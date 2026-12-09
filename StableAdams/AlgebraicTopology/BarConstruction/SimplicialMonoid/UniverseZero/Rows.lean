module

public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseZero.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rows of the strict bar are `Mᵖ × X`

For a simplicial monoid action `A` and a bar degree `p`, a `p`-simplex of the nerve of the action category in
degree `n` is a string `x₀ →a₁ x₁ → ⋯ →aₚ xₚ` with `x_{i+1} = aᵢ₊₁ • xᵢ`, hence the same as `(a₁, …, aₚ; x₀)`:

* `orb`, `toData`, `ofData`, `toData_ofData`, `ofData_toData`;
* **`rowHom A p : row_p (barB A) ⟶ Mᵖ × X`** and **`isIso_rowHom`**: the row of the bar is the product;
* **`rowHom_barMap`**: under these isomorphisms the row of the bar of an equivariant map `(φ, g)` is `φᵖ × g`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar

variable (A : SAct) {n : SimplexCategoryᵒᵖ} {p : ℕ}

/-- The orbit of `x` along the string `a`. -/
def orb (a : Fin p → A.M.obj n) (x : A.X.obj n) (k : ℕ) : A.X.obj n :=
  Nat.rec x (fun k o => if h : k < p then A.act n (a ⟨k, h⟩) o else o) k

lemma orb_succ (a : Fin p → A.M.obj n) (x : A.X.obj n) (i : Fin p) :
    orb A a x (i.val + 1) = A.act n (a i) (orb A a x i.val) := by
  change (if h : i.val < p then A.act n (a ⟨i.val, h⟩) (orb A a x i.val) else orb A a x i.val) = _
  simp [i.isLt]

lemma hom_val_congr {x y : ActCat A n} {f g : x ⟶ y} (h : f = g) : f.1 = g.1 := by rw [h]

lemma val_conj {x x' y y' : ActCat A n} (e : x = x') (g : x' ⟶ y') (e' : y' = y) :
    (eqToHom e ≫ g ≫ eqToHom e').1 = g.1 := by
  subst e e'
  rw [comp_val, comp_val, eqToHom_val, eqToHom_val, one_mul, mul_one]

/-- A `p`-string from its data. -/
def ofData (d : (Fin p → A.M.obj n) × A.X.obj n) : ComposableArrows (ActCat A n) p :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => orb A d.1 d.2 i.val)
    (fun i => ⟨d.1 i, (orb_succ A d.1 d.2 i).symm⟩)

/-- The data of a `p`-string. -/
def toData (F : ComposableArrows (ActCat A n) p) : (Fin p → A.M.obj n) × A.X.obj n :=
  (fun i => (F.map' i.val (i.val + 1)).1, F.obj' 0)

lemma toData_ofData (d : (Fin p → A.M.obj n) × A.X.obj n) : toData A (ofData A d) = d := by
  refine Prod.ext (funext fun i => ?_) rfl
  show ((ofData A d).map' i.val (i.val + 1)).1 = d.1 i
  unfold ofData
  exact hom_val_congr A (ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt)

lemma obj_eq_orb (F : ComposableArrows (ActCat A n) p) (k : ℕ) (hk : k < p + 1) :
    F.obj ⟨k, hk⟩ = orb A (toData A F).1 (toData A F).2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := (F.map' k (k + 1)).2
    rw [orb_succ A (toData A F).1 (toData A F).2 ⟨k, by omega⟩, ← ih (by omega)]
    exact h.symm

lemma ofData_toData (F : ComposableArrows (ActCat A n) p) : ofData A (toData A F) = F := by
  refine ComposableArrows.ext (fun i => (obj_eq_orb A F i.val i.isLt).symm) (fun i hi => ?_)
  apply Subtype.ext
  exact (hom_val_congr A (ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi)).trans (val_conj A _ (F.map' i (i + 1)) _).symm

variable (p)

/-- The underlying simplicial set of the monoid. -/
abbrev Mset : SSet.{0} := A.M ⋙ forget MonCat

/-- **The row of the bar is `Mᵖ × X`.** -/
def rowHom : (barB A).obj (op ⦋p⦌) ⟶ StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset A) p ⊗ A.X where
  app n := TypeCat.ofHom fun F => toData A (n := n) (p := p) F
  naturality _ _ _ := rfl

instance isIso_rowHom : IsIso (rowHom A p) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
  rw [isIso_iff_bijective]
  exact ⟨fun F G h => (ofData_toData A F).symm.trans ((congrArg (ofData A) h).trans (ofData_toData A G)),
    fun d => ⟨ofData A d, toData_ofData A d⟩⟩

variable {A} {B : SAct}

/-- **The rows of the bar of an equivariant map.** -/
theorem rowHom_barMap (h : SActHom A B) :
    (barMap h).app (op ⦋p⦌) ≫ rowHom B p =
      rowHom A p ≫ (StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight h.φ (forget MonCat)) p ⊗ₘ h.g) := rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar
