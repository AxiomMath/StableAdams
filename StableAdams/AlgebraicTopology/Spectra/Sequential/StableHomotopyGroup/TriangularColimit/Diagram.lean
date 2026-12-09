module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeSuspension
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The triangular suspension group diagram

For a strict sequential pointed simplicial spectrum `E` (`StableAdams.GammaSpaceHomotopyTheory.Spectrum`) and `q : ℤ`, with
`N = max(0, 3 - q)` (`triN q = (3 - q).toNat`):

* `Tq q`: the pairs `(n, m)` with `N ≤ n ≤ m`, ordered coordinatewise (a directed preorder,
  `Tq.directed`);
* `triG E q n m = π_{q+m}(Σ^{m-n}|Eₙ|, *)`, written additively (`AddCommGrpCat`); the degree
  `q + m ≥ 3` is `triDeg q m + 2` (`triDeg_add_two`);
* increasing `m` at fixed `n` is `S_abs` (`mTrans`), increasing `n` at fixed `m > n` is the map
  induced by `Σ^{m-n-1}σₙ` where `σₙ = realSigma E n : Σ|Eₙ| → |Eₙ₊₁|` is the realized structure
  map consuming the INNERMOST suspension (`nTrans`; `Σ^{m-n}|Eₙ| = Σ^{m-n-1}(Σ|Eₙ|)` by the
  canonical identification `iterSwap`, the identity on nested coordinates);
* a general comparable pair: first increase `m`, then increase `n` (`triTrans`);
* a spectrum morphism acts by its actual realized maps `Σ^{m-n}|fₙ|` (`triMap`).

The only identifications used are the equalities of indices `(q+m+1)` / `m+1-n` (via `eqToHom`
on the index-defined objects) and the coordinate identification `iterSwap`.
-/

open CategoryTheory
open scoped unitInterval Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-! ### Iterated suspensions of maps, and the innermost identification -/

section IterMaps

/-- A based map of pointed spaces. -/
abbrev PtSp.Hom (P Q : PtSp.{u}) := {g : C(P.X, Q.X) // g P.base = Q.base}

/-- `Σ g`. -/
def PtSp.Hom.susp {P Q : PtSp.{u}} (g : P.Hom Q) : P.susp.Hom Q.susp :=
  ⟨Susp.map g.1 g.2, Susp.map_pt g.1 g.2⟩

/-- `Σ^k g`. -/
def PtSp.Hom.iter {P Q : PtSp.{u}} (g : P.Hom Q) : (k : ℕ) → (P.iter k).Hom (Q.iter k)
  | 0 => g
  | k + 1 => (g.iter k).susp

/-- The canonical identification `Σ^{k+1} P = Σ(Σ^k P) → Σ^k(Σ P)`. -/
def iterSwap (P : PtSp.{u}) : (k : ℕ) → (P.iter (k + 1)).Hom (P.susp.iter k)
  | 0 => ⟨ContinuousMap.id _, rfl⟩
  | k + 1 => (iterSwap P k).susp

end IterMaps

/-! ### The index poset -/

/-- `N = max(0, 3 - q)`. -/
def triN (q : ℤ) : ℕ := (3 - q).toNat

/-- The poset `T_q` of pairs `(n, m)` with `N ≤ n ≤ m`, ordered coordinatewise. -/
def Tq (q : ℤ) : Type := {p : ℕ × ℕ // triN q ≤ p.1 ∧ p.1 ≤ p.2}

instance (q : ℤ) : Preorder (Tq q) := inferInstanceAs (Preorder {p : ℕ × ℕ // triN q ≤ p.1 ∧ p.1 ≤ p.2})

theorem Tq.le_iff {q : ℤ} (p p' : Tq q) : p ≤ p' ↔ p.1.1 ≤ p'.1.1 ∧ p.1.2 ≤ p'.1.2 :=
  Iff.rfl

instance (q : ℤ) : Nonempty (Tq q) := ⟨⟨(triN q, triN q), le_rfl, le_rfl⟩⟩

/-- `T_q` is directed. -/
theorem Tq.directed (q : ℤ) : IsDirected (Tq q) (· ≤ ·) := by
  refine ⟨fun p p' => ⟨⟨(max p.1.1 p'.1.1, max p.1.2 p'.1.2), ?_, ?_⟩, ?_, ?_⟩⟩
  · exact le_max_of_le_left p.2.1
  · exact max_le_max p.2.2 p'.2.2
  · exact ⟨le_max_left _ _, le_max_left _ _⟩
  · exact ⟨le_max_right _ _, le_max_right _ _⟩

/-- The degree offset: `q + m = triDeg q m + 2` once `q + m ≥ 2`. -/
def triDeg (q : ℤ) (m : ℕ) : ℕ := (q + m).toNat - 2

theorem triDeg_add_two {q : ℤ} {m : ℕ} (h : triN q ≤ m) : ((triDeg q m + 2 : ℕ) : ℤ) = q + m := by
  unfold triDeg triN at *; omega

theorem triDeg_succ {q : ℤ} {m : ℕ} (h : triN q ≤ m) : triDeg q (m + 1) = triDeg q m + 1 := by
  unfold triDeg triN at *; push_cast; omega

/-! ### The groups -/

open Simplicial in
/-- The pointed realization `(|Eₙ|, *)`. -/
def realPtSp (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n : ℕ) : PtSp.{u} := ⟨|PtSSet.toSSet.obj (E.E n)|, E.rb n⟩

/-- `π_{d+2}(Σ^k |Eₙ|, *)`, additively. -/
def triObj (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n d k : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Additive (HomotopyGroup (Fin (d + 2)) ((realPtSp E n).iter k).X
    ((realPtSp E n).iter k).base))

/-- **`G_q(E)_{n,m} = π_{q+m}(Σ^{m-n}|Eₙ|, *)`** (`q + m = triDeg q m + 2`). -/
def triG (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) (n m : ℕ) : AddCommGrpCat.{u} :=
  triObj E n (triDeg q m) (m - n)

/-- The suspension step `S_abs : π_{d+2}(Σ^k Y) → π_{d+3}(Σ^{k+1} Y)`. -/
def sStep (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n d k : ℕ) : triObj E n d k ⟶ triObj E n (d + 1) (k + 1) :=
  AddCommGrpCat.ofHom (sAbsHom (x₀ := ((realPtSp E n).iter k).base) (d + 1)).toAdditive

/-- The based map `Σ^k σₙ ∘ iterSwap : Σ^{k+1}|Eₙ| → Σ^k|Eₙ₊₁|`. -/
def sigmaIter (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n k : ℕ) :
    ((realPtSp E n).iter (k + 1)).Hom ((realPtSp E (n + 1)).iter k) :=
  let sg : (realPtSp E n).susp.Hom (realPtSp E (n + 1)) := ⟨realSigma E n, realSigma_pt E n⟩
  ⟨((sg.iter k).1).comp (iterSwap (realPtSp E n) k).1, by
    change (sg.iter k).1 ((iterSwap (realPtSp E n) k).1 _) = _
    rw [(iterSwap (realPtSp E n) k).2, (sg.iter k).2]⟩

/-- The structure step: the map induced by `Σ^k σₙ`, `π_{d+2}(Σ^{k+1}|Eₙ|) → π_{d+2}(Σ^k|Eₙ₊₁|)`. -/
def sigmaStep (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n d k : ℕ) :
    triObj E n d (k + 1) ⟶ triObj E (n + 1) d k :=
  AddCommGrpCat.ofHom (HomotopyGroup.mapHom (N := Fin (d + 2)) (sigmaIter E n k).1
    (sigmaIter E n k).2).toAdditive

/-- **Increasing `m` at fixed `n`** uses `S_abs`. -/
def mTrans (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) :
    triG E q n m ⟶ triG E q n (m + 1) :=
  sStep E n (triDeg q m) (m - n) ≫ eqToHom (by
    unfold triG
    rw [triDeg_succ (hn.trans hm), Nat.succ_sub hm])

/-- **Increasing `n` at fixed `m > n`** uses the map induced by `Σ^{m-n-1}σₙ`, which consumes the
innermost suspension. -/
def nTrans (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) (n m : ℕ) (hm : n < m) :
    triG E q n m ⟶ triG E q (n + 1) m :=
  eqToHom (by
    unfold triG
    rw [show m - n = m - (n + 1) + 1 by omega]) ≫ sigmaStep E n (triDeg q m) (m - (n + 1))

/-- `j` steps in `m`. -/
def mIter (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) :
    (j : ℕ) → (triG E q n m ⟶ triG E q n (m + j))
  | 0 => 𝟙 _
  | j + 1 => mIter E q n m hn hm j ≫ mTrans E q n (m + j) hn (hm.trans (Nat.le_add_right _ _))

/-- `i` steps in `n` at fixed `m`. -/
def nIter (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) (n m : ℕ) :
    (i : ℕ) → n + i ≤ m → (triG E q n m ⟶ triG E q (n + i) m)
  | 0, _ => 𝟙 _
  | i + 1, h => nIter E q n m i (by omega) ≫ nTrans E q (n + i) m (by omega)

/-- **The transition of a comparable pair** `(n, m) ≤ (n', m')`: first increase `m`, then `n`. -/
def triTrans (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) {p p' : Tq q} (h : p ≤ p') :
    triG E q p.1.1 p.1.2 ⟶ triG E q p'.1.1 p'.1.2 :=
  mIter E q p.1.1 p.1.2 p.2.1 p.2.2 (p'.1.2 - p.1.2) ≫
    eqToHom (congrArg (triG E q p.1.1) (Nat.add_sub_cancel' ((Tq.le_iff p p').1 h).2)) ≫
    nIter E q p.1.1 p'.1.2 (p'.1.1 - p.1.1)
      (by have := p'.2.2; have := ((Tq.le_iff p p').1 h).1; omega) ≫
    eqToHom (congrArg (fun n => triG E q n p'.1.2) (Nat.add_sub_cancel' ((Tq.le_iff p p').1 h).1))

/-- **A spectrum morphism acts by its actual realized maps** `Σ^{m-n}|fₙ|`. -/
def triMap {E E' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (f : E ⟶ E') (q : ℤ) (n m : ℕ) :
    triG E q n m ⟶ triG E' q n m :=
  let g : (realPtSp E n).Hom (realPtSp E' n) := ⟨(realMap f n).f, (realMap f n).map_pt⟩
  AddCommGrpCat.ofHom (HomotopyGroup.mapHom (N := Fin (triDeg q m + 2)) (g.iter (m - n)).1
    (g.iter (m - n)).2).toAdditive

/-! ### Unfolding lemmas -/

theorem sStep_apply (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n d k : ℕ)
    (p : Ω^ (Fin (d + 2)) ((realPtSp E n).iter k).X ((realPtSp E n).iter k).base) :
    sStep E n d k (Additive.ofMul ⟦p⟧) = Additive.ofMul ⟦sAbs p⟧ := rfl

theorem sigmaStep_apply (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n d k : ℕ)
    (p : Ω^ (Fin (d + 2)) ((realPtSp E n).iter (k + 1)).X ((realPtSp E n).iter (k + 1)).base) :
    sigmaStep E n d k (Additive.ofMul ⟦p⟧) =
      Additive.ofMul ⟦GenLoop.map (sigmaIter E n k).1 (sigmaIter E n k).2 p⟧ := rfl

open Simplicial in
/-- Relation to the original sequential transitions: at `k = 0`, `σₙ ∘ S_abs` (`m` then `n`) is
exactly the loop-shift transition `suspLoop` of `π_q^{seq}`. -/
theorem sigmaStep_sStep_zero (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n d : ℕ)
    (p : Ω^ (Fin (d + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    sigmaStep E n (d + 1) 0 (sStep E n d 0 (Additive.ofMul ⟦p⟧)) =
      Additive.ofMul ⟦E.suspLoop n (d + 2) p⟧ := rfl

/-! ### Ingredient for the colimit identification: the elementary square -/

/-- **The elementary square commutes literally** (no coordinate permutation): suspending
`Σ^k σₙ` is `Σ^{k+1} σₙ`, consuming the same innermost interval, and `S_abs` appends the new
outer interval last. On the index-defined objects:
`sStep ≫ sigmaStep = sigmaStep ≫ sStep : π_{d+2}(Σ^{k+1}|Eₙ|) → π_{d+3}(Σ^{k+1}|Eₙ₊₁|)`. -/
theorem elementary_square (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (n d k : ℕ) :
    sStep E n d (k + 1) ≫ sigmaStep E n (d + 1) (k + 1) =
      sigmaStep E n d k ≫ sStep E (n + 1) d k := by
  ext x
  induction x using Additive.rec with | _ x => ?_
  induction x using Quotient.inductionOn with | h p => rfl

end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
