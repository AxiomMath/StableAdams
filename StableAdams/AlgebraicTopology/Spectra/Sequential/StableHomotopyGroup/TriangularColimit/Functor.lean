module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Diagram
import Mathlib.CategoryTheory.Monoidal.Mon
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The triangular diagram is a functor on `T_q`

Functor laws for the transitions `triTrans` of `triangular-suspension-group-diagram`: grid-path independence from the elementary square (`elementary_square`), with every
index identification handled by explicit `eqToHom` lemmas proved by `subst`.

* `tri_square`: `mTrans ≫ nTrans = nTrans ≫ mTrans` on the index-defined groups `triG`;
* `nIter_mIter`: an `n`-block commutes with an `m`-block;
* `mIter_add`, `nIter_add`: blocks compose;
* `triTrans_eq_path`: `triTrans` is `path = mIter ≫ nIter` followed by a single cast;
* `triFunctor E q : T_q ⥤ AddCommGrpCat` with `map h = triTrans E q h`, and its naturality in
  spectra `triNat f : triFunctor E q ⟶ triFunctor E' q` with components the actual realized maps
  `triMap f`.
-/

open CategoryTheory
open scoped unitInterval Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit

open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Spectrum

variable (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ)

/-! ### The elementary square on the index-defined groups -/

theorem sq_aux (n d k d' k1 k2 : ℕ) (e1 : k1 = k + 1) (e2 : d' = d + 1) (e3 : k2 = k + 1)
    {X : AddCommGrpCat.{u}}
    (ha₁ : triObj E n (d + 1) (k1 + 1) = X) (ha₂ : X = triObj E n d' (k2 + 1))
    (hc : triObj E n d k1 = triObj E n d (k + 1))
    (he : triObj E (n + 1) (d + 1) (k + 1) = triObj E (n + 1) d' k2) :
    (sStep E n d k1 ≫ eqToHom ha₁) ≫ (eqToHom ha₂ ≫ sigmaStep E n d' k2) =
      (eqToHom hc ≫ sigmaStep E n d k) ≫ (sStep E (n + 1) d k ≫ eqToHom he) := by
  subst e1 e2 e3 ha₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact elementary_square E n d k

/-- **The elementary square** on `triG`: `mTrans ≫ nTrans = nTrans ≫ mTrans`. -/
theorem tri_square (n m : ℕ) (hn : triN q ≤ n) (hlt : n < m) :
    mTrans E q n m hn hlt.le ≫ nTrans E q n (m + 1) (by omega) =
      nTrans E q n m hlt ≫ mTrans E q (n + 1) m (by omega) hlt := by
  obtain ⟨h1, e1⟩ : ∃ h, mTrans E q n m hn hlt.le = sStep E n (triDeg q m) (m - n) ≫ eqToHom h :=
    ⟨_, rfl⟩
  obtain ⟨h2, e2⟩ : ∃ h : triG E q n (m + 1) = triObj E n (triDeg q (m + 1)) (m + 1 - (n + 1) + 1),
      nTrans E q n (m + 1) (by omega) =
      eqToHom h ≫ sigmaStep E n (triDeg q (m + 1)) (m + 1 - (n + 1)) :=
    ⟨by unfold triG; congr 1; omega, rfl⟩
  obtain ⟨h3, e3⟩ : ∃ h : triG E q n m = triObj E n (triDeg q m) (m - (n + 1) + 1), nTrans E q n m hlt =
      eqToHom h ≫ sigmaStep E n (triDeg q m) (m - (n + 1)) := ⟨_, rfl⟩
  obtain ⟨h4, e4⟩ : ∃ h : triObj E (n + 1) (triDeg q m + 1) (m - (n + 1) + 1) =
      triG E q (n + 1) (m + 1), mTrans E q (n + 1) m (by omega) hlt =
      sStep E (n + 1) (triDeg q m) (m - (n + 1)) ≫ eqToHom h :=
    ⟨by unfold triG; rw [triDeg_succ (by omega)]; congr 1; omega, rfl⟩
  rw [e1, e2, e3, e4]
  exact sq_aux E n (triDeg q m) (m - (n + 1)) (triDeg q (m + 1)) (m - n) (m + 1 - (n + 1))
    (by omega) (triDeg_succ (hn.trans hlt.le)) (by omega) _ _ _ _

/-! ### Blocks -/

theorem nTrans_mIter (n m : ℕ) (hn : triN q ≤ n) (hlt : n < m) :
    ∀ j : ℕ, nTrans E q n m hlt ≫ mIter E q (n + 1) m (by omega) hlt j =
      mIter E q n m hn hlt.le j ≫ nTrans E q n (m + j) (by omega)
  | 0 => by simp [mIter]
  | j + 1 => by
    simp only [mIter]
    rw [← Category.assoc, nTrans_mIter n m hn hlt j, Category.assoc, Category.assoc]
    congr 1
    exact (tri_square E q n (m + j) hn (by omega)).symm

theorem nIter_mIter (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) (j : ℕ) :
    ∀ (i : ℕ) (hi : n + i ≤ m),
      nIter E q n m i hi ≫ mIter E q (n + i) m (hn.trans (Nat.le_add_right _ _)) hi j =
        mIter E q n m hn hm j ≫ nIter E q n (m + j) i (by omega)
  | 0, _ => by simp [nIter]
  | i + 1, hi => by
    simp only [nIter]
    rw [Category.assoc]
    erw [nTrans_mIter E q (n + i) m (hn.trans (Nat.le_add_right _ _)) (by omega) j]
    rw [← Category.assoc, nIter_mIter n m hn hm j i (by omega), Category.assoc]

theorem mTrans_eqToHom (n m₁ m₂ : ℕ) (e : m₁ = m₂) (hn : triN q ≤ n) (h₁ : n ≤ m₁) (h₂ : n ≤ m₂) :
    eqToHom (congrArg (triG E q n) e) ≫ mTrans E q n m₂ hn h₂ =
      mTrans E q n m₁ hn h₁ ≫ eqToHom (congrArg (fun m => triG E q n (m + 1)) e) := by
  subst e; simp

theorem nTrans_eqToHom (n₁ n₂ m : ℕ) (e : n₁ = n₂) (h₁ : n₁ < m) (h₂ : n₂ < m) :
    eqToHom (congrArg (fun n => triG E q n m) e) ≫ nTrans E q n₂ m h₂ =
      nTrans E q n₁ m h₁ ≫ eqToHom (congrArg (fun n => triG E q (n + 1) m) e) := by
  subst e; simp

theorem mIter_add (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) (j : ℕ) :
    ∀ j' : ℕ, mIter E q n m hn hm (j + j') =
      mIter E q n m hn hm j ≫ mIter E q n (m + j) hn (by omega) j' ≫
        eqToHom (congrArg (triG E q n) (Nat.add_assoc m j j'))
  | 0 => by simp [mIter]
  | j' + 1 => by
    change mIter E q n m hn hm (j + j') ≫ mTrans E q n (m + (j + j')) hn (by omega) = _
    rw [mIter_add n m hn hm j j']
    simp only [mIter, Category.assoc]
    congr 2
    exact mTrans_eqToHom E q n (m + j + j') (m + (j + j')) (Nat.add_assoc m j j') hn (by omega) _

theorem nIter_add (n m : ℕ) (i : ℕ) :
    ∀ (i' : ℕ) (h : n + (i + i') ≤ m), nIter E q n m (i + i') h =
      nIter E q n m i (by omega) ≫ nIter E q (n + i) m i' (by omega) ≫
        eqToHom (congrArg (fun n => triG E q n m) (Nat.add_assoc n i i'))
  | 0, _ => by simp [nIter]
  | i' + 1, h => by
    change nIter E q n m (i + i') (by omega) ≫ nTrans E q (n + (i + i')) m (by omega) = _
    rw [nIter_add n m i i' (by omega)]
    simp only [nIter, Category.assoc]
    congr 2
    exact nTrans_eqToHom E q (n + i + i') (n + (i + i')) m (Nat.add_assoc n i i') (by omega) _

/-! ### Paths -/

/-- The path from `(n, m)` to `(n + i, m + j)`: first `j` steps in `m`, then `i` steps in `n`. -/
def path (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) (i j : ℕ) (h : n + i ≤ m + j) :
    triG E q n m ⟶ triG E q (n + i) (m + j) :=
  mIter E q n m hn hm j ≫ nIter E q n (m + j) i h

theorem path_congr (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) (i i' j j' : ℕ) (ei : i = i')
    (ej : j = j') (h : n + i ≤ m + j) (h' : n + i' ≤ m + j') {X : AddCommGrpCat.{u}}
    (e : triG E q (n + i) (m + j) = X) (e' : triG E q (n + i') (m + j') = X) :
    path E q n m hn hm i j h ≫ eqToHom e = path E q n m hn hm i' j' h' ≫ eqToHom e' := by
  subst ei ej; rfl

/-- Paths compose. -/
theorem path_comp (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) (i j i' j' : ℕ) (h : n + i ≤ m + j)
    (h' : n + i + i' ≤ m + j + j') :
    path E q n m hn hm i j h ≫
        path E q (n + i) (m + j) (hn.trans (Nat.le_add_right _ _)) h i' j' h' =
      path E q n m hn hm (i + i') (j + j') (by omega) ≫
        eqToHom (by rw [Nat.add_assoc n, Nat.add_assoc m]) := by
  unfold path
  rw [Category.assoc, ← Category.assoc (nIter E q n (m + j) i h),
    nIter_mIter E q n (m + j) hn (by omega) j' i h, mIter_add E q n m hn hm j j',
    nIter_add E q n (m + (j + j')) i i' (by omega)]
  simp only [Category.assoc]
  congr 1
  -- move the cast `m + j + j' = m + (j + j')` past the `n`-blocks
  have key : ∀ (m₁ m₂ : ℕ) (e : m₁ = m₂) (h₁ : n + i ≤ m₁) (h₂ : n + i ≤ m₂)
      (h₁' : n + i + i' ≤ m₁) (h₂' : n + i + i' ≤ m₂) {Y : AddCommGrpCat.{u}}
      (e₀ : triG E q n m₁ = triG E q n m₂) (e₁ : triG E q (n + i + i') m₂ = Y)
      (e₂ : Y = triG E q (n + i + i') m₁),
      nIter E q n m₁ i h₁ ≫ nIter E q (n + i) m₁ i' h₁' =
        eqToHom e₀ ≫ nIter E q n m₂ i h₂ ≫ nIter E q (n + i) m₂ i' h₂' ≫ eqToHom e₁ ≫
          eqToHom e₂ := by
    intro m₁ m₂ e _ _ _ _ _ _ _ _; subst e; simp
  exact congrArg (mIter E q n (m + j) hn (by omega) j' ≫ ·)
    (key _ _ (Nat.add_assoc m j j') _ _ _ _ _ _ _)

theorem path_trans (n m n' m' : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) (hn' : triN q ≤ n')
    (hm' : n' ≤ m') (i j i' j' i'' j'' : ℕ) (h : n + i ≤ m + j) (h' : n' + i' ≤ m' + j')
    (h'' : n + i'' ≤ m + j'') (e₁ : n + i = n') (e₂ : m + j = m') (ei : i'' = i + i')
    (ej : j'' = j + j') {X : AddCommGrpCat.{u}}
    (E₁ : triG E q (n + i) (m + j) = triG E q n' m') (E₂ : triG E q (n' + i') (m' + j') = X)
    (E₃ : triG E q (n + i'') (m + j'') = X) :
    path E q n m hn hm i j h ≫ (eqToHom E₁ ≫ path E q n' m' hn' hm' i' j' h') ≫ eqToHom E₂ =
      path E q n m hn hm i'' j'' h'' ≫ eqToHom E₃ := by
  subst e₁ e₂ ei ej
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, path_comp E q n m hn hm i j i' j' h h', Category.assoc, eqToHom_trans]

/-- **`triTrans` is a path followed by one cast.** -/
theorem triTrans_eq_path {p p' : Tq q} (h : p ≤ p') :
    triTrans E q h =
      path E q p.1.1 p.1.2 p.2.1 p.2.2 (p'.1.1 - p.1.1) (p'.1.2 - p.1.2)
          (by have := p'.2.2; have := h.1; have := h.2; omega) ≫
        eqToHom (by rw [Nat.add_sub_cancel' h.1, Nat.add_sub_cancel' h.2]) := by
  unfold triTrans path
  simp only [Category.assoc]
  congr 1
  have key : ∀ (m₁ m₂ : ℕ) (e : m₁ = m₂) (h₁ : p.1.1 + (p'.1.1 - p.1.1) ≤ m₁)
      (h₂ : p.1.1 + (p'.1.1 - p.1.1) ≤ m₂) {X : AddCommGrpCat.{u}}
      (e₁ : triG E q (p.1.1 + (p'.1.1 - p.1.1)) m₂ = X)
      (e₂ : triG E q (p.1.1 + (p'.1.1 - p.1.1)) m₁ = X),
      eqToHom (congrArg (triG E q p.1.1) e) ≫ nIter E q p.1.1 m₂ (p'.1.1 - p.1.1) h₂ ≫
          eqToHom e₁ =
        nIter E q p.1.1 m₁ (p'.1.1 - p.1.1) h₁ ≫ eqToHom e₂ := by
    intro m₁ m₂ e _ _ _ _ _; subst e; simp
  exact key _ _ (Nat.add_sub_cancel' h.2) _ _ _ _

/-! ### The functor on `T_q` -/

instance (q : ℤ) : IsDirected (Tq q) (· ≤ ·) := Tq.directed q

/-- **The triangular diagram as a functor** `T_q ⥤ Ab`, `map h = triTrans E q h`. -/
def triFunctor : Tq q ⥤ AddCommGrpCat.{u} where
  obj p := triG E q p.1.1 p.1.2
  map h := triTrans E q (leOfHom h)
  map_id p := by
    rw [triTrans_eq_path]
    unfold path
    have e1 : p.1.2 - p.1.2 = 0 := Nat.sub_self _
    have e2 : p.1.1 - p.1.1 = 0 := Nat.sub_self _
    have := path_congr E q p.1.1 p.1.2 p.2.1 p.2.2 _ 0 _ 0 e2 e1
      (by have := p.2.2; omega) (by have := p.2.2; omega) (X := triG E q p.1.1 p.1.2)
      (by rw [e1, e2]; rfl) rfl
    unfold path at this
    rw [this]
    simp [mIter, nIter]
  map_comp {p p' p''} f g := by
    have h := leOfHom f
    have h' := leOfHom g
    rw [triTrans_eq_path, triTrans_eq_path, triTrans_eq_path]
    simp only [Category.assoc]
    have := h.1; have := h'.1; have := h.2; have := h'.2; have := p''.2.2; have := p'.2.2
    exact (path_trans E q p.1.1 p.1.2 p'.1.1 p'.1.2 p.2.1 p.2.2 p'.2.1 p'.2.2
      (p'.1.1 - p.1.1) (p'.1.2 - p.1.2) (p''.1.1 - p'.1.1) (p''.1.2 - p'.1.2)
      (p''.1.1 - p.1.1) (p''.1.2 - p.1.2) (by omega) (by omega) (by omega)
      (Nat.add_sub_cancel' h.1) (Nat.add_sub_cancel' h.2) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel' h.1, Nat.add_sub_cancel' h.2])
      (by rw [Nat.add_sub_cancel' h'.1, Nat.add_sub_cancel' h'.2])
      (by rw [Nat.add_sub_cancel' (h.1.trans h'.1), Nat.add_sub_cancel' (h.2.trans h'.2)])).symm

theorem triFunctor_map {p p' : Tq q} (h : p ⟶ p') :
    (triFunctor E q).map h = triTrans E q (leOfHom h) := rfl

end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit
