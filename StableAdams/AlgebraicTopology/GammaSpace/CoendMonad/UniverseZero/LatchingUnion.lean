module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.SegalAdjunction
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Latching unions of reduced `Π`-diagrams

For reduced `Π`-diagrams `X : Π ⥤ sSet_*`
(`SignedWordHammockDiagram.PiSegal.PiCat`, `redProp`):

* `isPi_of_injOn`: a map of finite pointed sets that is injective on the elements not sent to the
  base point is in `Π`; `iPi S`: the ordered injection `ι_S : 𝐬 → 𝐩` onto `S`, in `Π`;
* `Im X S`: the image of `X(ι_S)`;
* `L X p = ⋃_j Im (univ.erase j)`, the latching union;
* `res g Q Q' h`: the restriction of a map `g` of simplicial sets to subcomplexes `Q ⟶ Q'`, with
  `res_ι`, `res_congr` and `res_homOfLE`.
-/

open CategoryTheory Opposite Simplicial Limits

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.PiSegal StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp

/-! ### The ordered injections `ι_S` -/

section Maps

variable {p : ℕ}

lemma isPi_of_injOn {m q : ℕ} (α : FinPt.of m ⟶ FinPt.of q)
    (h : ∀ i j : Fin m, α.toFun i.succ = α.toFun j.succ → α.toFun i.succ ≠ 0 → i = j) :
    IsPi α := by
  rw [isPi_iff_injOn]
  intro x y hxy hx
  induction x using Fin.cases with
  | zero => exact absurd α.map_zero hx
  | succ i =>
    induction y using Fin.cases with
    | zero => exact absurd (hxy.trans α.map_zero) hx
    | succ j => rw [h i j hxy hx]

/-- The ordered injection `ι_S : 𝐬 → 𝐩` onto `S`. -/
def iFun (S : Finset (Fin p)) : Fin (S.card + 1) → Fin (p + 1) :=
  Fin.cases 0 fun k => (S.orderEmbOfFin rfl k).succ

/-- `ι_S` in `Π`. -/
def iPi (S : Finset (Fin p)) : P S.card ⟶ P p :=
  ⟨⟨iFun S, rfl⟩, isPi_of_injOn _ fun i j hij _ => (S.orderEmbOfFin rfl).injective
    (Fin.succ_injective _ hij)⟩

end Maps

/-! ### Images and the latching union -/

section Sub

variable (X : PiCat ⥤ PtSSet.{0}) {p : ℕ}

/-- `X(𝐩)` as a simplicial set. -/
abbrev Xp (p : ℕ) : SSet.{0} := PtSSet.toSSet.obj (X.obj (P p))

/-- `X(α)` as a map of simplicial sets. -/
abbrev Xm {m q : ℕ} (α : P m ⟶ P q) : Xp X m ⟶ Xp X q := PtSSet.toSSet.map (X.map α)

/-- The image of the ordered injection `ι_S`. -/
def Im (S : Finset (Fin p)) : (Xp X p).Subcomplex := SSet.Subcomplex.range (Xm X (iPi S))

/-- **The latching union** `L_p X = ⋃_j Im(ι_{𝐩 ∖ j})`. -/
def L (p : ℕ) : (Xp X p).Subcomplex := ⨆ j : Fin p, Im X (Finset.univ.erase j)

/-- The latching inclusion is a monomorphism. -/
instance (p : ℕ) : Mono (L X p).ι := inferInstance

end Sub

/-! ### Restriction to subcomplexes -/

section Union

universe u

variable {A A' : SSet.{u}} (g : A ⟶ A')

/-- The restriction of `g` to subcomplexes `Q ⟶ Q'`. -/
def res (Q : A.Subcomplex) (Q' : A'.Subcomplex) (h : Q ≤ Q'.preimage g) :
    (Q : SSet.{u}) ⟶ (Q' : SSet.{u}) :=
  SSet.Subcomplex.lift (Q.ι ≫ g) (by rintro k _ ⟨x, rfl⟩; exact h k x.2)

@[reassoc]
lemma res_ι (Q : A.Subcomplex) (Q' : A'.Subcomplex) (h : Q ≤ Q'.preimage g) :
    res g Q Q' h ≫ Q'.ι = Q.ι ≫ g := rfl

lemma res_congr {Q₁ Q₂ : A.Subcomplex} {Q₁' Q₂' : A'.Subcomplex} (e : Q₁ = Q₂) (e' : Q₁' = Q₂')
    (h₁ : Q₁ ≤ Q₁'.preimage g) (h₂ : Q₂ ≤ Q₂'.preimage g)
    (hw : SSetW.IsWeakEquivalence (res g Q₁ Q₁' h₁)) : SSetW.IsWeakEquivalence (res g Q₂ Q₂' h₂) := by
  subst e e'; exact hw

lemma res_homOfLE {Q R : A.Subcomplex} {Q' R' : A'.Subcomplex} (hQ : Q ≤ R) (hQ' : Q' ≤ R')
    (h : Q ≤ Q'.preimage g) (h' : R ≤ R'.preimage g) :
    SSet.Subcomplex.homOfLE hQ ≫ res g R R' h' = res g Q Q' h ≫ SSet.Subcomplex.homOfLE hQ' := by
  rw [← cancel_mono R'.ι]
  simp only [Category.assoc, res_ι, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι_assoc]

end Union

/-! ### Maps of reduced `Π`-diagrams -/

section Weak

variable {X Y : PiCat ⥤ PtSSet.{0}} (f : X ⟶ Y) {p : ℕ}

/-- `f(𝐩)` as a map of simplicial sets. -/
abbrev fp (p : ℕ) : Xp X p ⟶ Xp Y p := PtSSet.toSSet.map (f.app (P p))

end Weak

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch
