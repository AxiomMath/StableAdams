module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Functor
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Shift.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The triangular suspension colimit identification

For a strict sequential pointed simplicial spectrum `E` (`StableAdams.GammaSpaceHomotopyTheory.Spectrum`) and every integer
`q`:

* the transitions of the triangular suspension group diagram form a functor
  `triFunctor E q : T_q ⥤ Ab`, naturally in spectra
  (`triNat f : triFunctor E q ⟶ triFunctor E' q`, components the actual realized maps
  `triMap f = Σ^{m-n}|fₙ|_*`);
* `T_q` is filtered, and the diagonal `diag q : ℕ ⥤ T_q`, `k ↦ (N + k, N + k)`, is final
  (`diag_final`), as is the tail inclusion `k ↦ k₀ + k` of `n ≥ N` into the defining tail
  `n ≥ max(0, 2 - q)` of `π_q^{seq}` (`shiftF_final`);
* on the diagonal the triangular transition is exactly the original stable transition
  (`diagIso : diag q ⋙ triFunctor E q ≅ shiftF q ⋙ E.stableDiagram q`, components the index
  identifications `eqToHom`);
* hence `triColimIso E q : colimit (triFunctor E q) ≅ π_q^{seq}(E)` (the existing
  `Spectrum.stableHomotopyGroup`, tail from `max(0, 2 - q)`), with its formula on
  representatives (`ι_triColimIso_hom`: `[n, m, a]` goes to the class, at stable level `m`, of
  the image of `a` along the triangular transitions to the diagonal) and its naturality with
  exactly the original spectrum-map homomorphisms `stableHomotopyGroupMap f q` (`triColimIso_natural`).

No transition is assumed injective.
-/

open CategoryTheory Limits
open scoped unitInterval Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit

open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

/-! ### Based-map lemmas for iterated suspensions -/

section PtMaps

theorem susp_map_congr {P Q R S : PtSp.{u}} (a : P.Hom Q) (b : Q.Hom S) (d : P.Hom R)
    (c : R.Hom S) (h : ∀ x, b.1 (a.1 x) = c.1 (d.1 x)) (z : P.susp.X) :
    b.susp.1 (a.susp.1 z) = c.susp.1 (d.susp.1 z) := by
  obtain ⟨p, rfl⟩ := Susp.mk_surjective P.base z
  change Susp.mk S.base (show KSpace (I × S.X) from
      ((show I × P.X from p).1, b.1 (a.1 (show I × P.X from p).2))) =
    Susp.mk S.base (show KSpace (I × S.X) from
      ((show I × P.X from p).1, c.1 (d.1 (show I × P.X from p).2)))
  rw [h]

theorem iter_congr {P Q R S : PtSp.{u}} (a : P.Hom Q) (b : Q.Hom S) (d : P.Hom R) (c : R.Hom S)
    (h : ∀ x, b.1 (a.1 x) = c.1 (d.1 x)) :
    ∀ (k : ℕ) (x : (P.iter k).X), (b.iter k).1 ((a.iter k).1 x) = (c.iter k).1 ((d.iter k).1 x)
  | 0, x => h x
  | k + 1, x => susp_map_congr _ _ _ _ (iter_congr a b d c h k) x

/-- Naturality of the innermost identification `iterSwap`. -/
theorem iterSwap_natural {P Q : PtSp.{u}} (g : P.Hom Q) :
    ∀ (k : ℕ) (x : (P.iter (k + 1)).X),
      (iterSwap Q k).1 ((g.iter (k + 1)).1 x) = ((g.susp).iter k).1 ((iterSwap P k).1 x)
  | 0, _ => rfl
  | k + 1, x => susp_map_congr _ _ _ _ (iterSwap_natural g k) x

end PtMaps

/-! ### Naturality in spectra -/

section Natural

variable {E E' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (f : E ⟶ E')

/-- The realized based map `|fₙ| : (|Eₙ|, *) → (|E'ₙ|, *)`. -/
def gHom (n : ℕ) : (realPtSp E n).Hom (realPtSp E' n) := ⟨(realMap f n).f, (realMap f n).map_pt⟩

/-- `Σ^k|fₙ|_*` on the index-defined groups. -/
def triObjMap (n d k : ℕ) : triObj E n d k ⟶ triObj E' n d k :=
  AddCommGrpCat.ofHom (HomotopyGroup.mapHom (N := Fin (d + 2)) ((gHom f n).iter k).1
    ((gHom f n).iter k).2).toAdditive

theorem triMap_eq (q : ℤ) (n m : ℕ) : triMap f q n m = triObjMap f n (triDeg q m) (m - n) := rfl

open Simplicial in
theorem realSigma_natural (n : ℕ) (z : Susp (E.rb n)) :
    (gHom f (n + 1)).1 (realSigma E n z) = realSigma E' n ((gHom f n).susp.1 z) := by
  obtain ⟨p, rfl⟩ := Susp.mk_surjective _ z
  exact (realStruct_naturality f n _ _).symm

theorem sigmaIter_natural (n k : ℕ) (x : ((realPtSp E n).iter (k + 1)).X) :
    ((gHom f (n + 1)).iter k).1 ((sigmaIter E n k).1 x) =
      (sigmaIter E' n k).1 (((gHom f n).iter (k + 1)).1 x) := by
  change ((gHom f (n + 1)).iter k).1 ((PtSp.Hom.iter (P := (realPtSp E n).susp)
      (Q := realPtSp E (n + 1)) ⟨realSigma E n, realSigma_pt E n⟩ k).1
        ((iterSwap (realPtSp E n) k).1 x)) =
    (PtSp.Hom.iter (P := (realPtSp E' n).susp) (Q := realPtSp E' (n + 1))
      ⟨realSigma E' n, realSigma_pt E' n⟩ k).1
        ((iterSwap (realPtSp E' n) k).1 (((gHom f n).iter (k + 1)).1 x))
  rw [iterSwap_natural (gHom f n) k x]
  exact iter_congr _ _ _ _ (realSigma_natural f n) k _

theorem sStep_natural (n d k : ℕ) :
    sStep E n d k ≫ triObjMap f n (d + 1) (k + 1) = triObjMap f n d k ≫ sStep E' n d k := by
  ext x
  induction x using Additive.rec with | _ x => ?_
  induction x using Quotient.inductionOn with | h p => rfl

theorem sigmaStep_natural (n d k : ℕ) :
    sigmaStep E n d k ≫ triObjMap f (n + 1) d k = triObjMap f n d (k + 1) ≫ sigmaStep E' n d k := by
  ext x
  induction x using Additive.rec with | _ x => ?_
  induction x using Quotient.inductionOn with | h p => ?_
  change Additive.ofMul (⟦GenLoop.map _ _ (GenLoop.map _ _ p)⟧ : HomotopyGroup _ _ _) =
    Additive.ofMul ⟦GenLoop.map _ _ (GenLoop.map _ _ p)⟧
  exact congrArg (fun z => Additive.ofMul (Quotient.mk _ z))
    (_root_.GenLoop.ext _ _ fun y => sigmaIter_natural f n k (p y))

theorem natM_aux (n d k d' k' : ℕ) (ed : d' = d + 1) (ek : k' = k + 1)
    (h : triObj E n (d + 1) (k + 1) = triObj E n d' k')
    (h' : triObj E' n (d + 1) (k + 1) = triObj E' n d' k') :
    (sStep E n d k ≫ eqToHom h) ≫ triObjMap f n d' k' =
      triObjMap f n d k ≫ (sStep E' n d k ≫ eqToHom h') := by
  subst ed ek
  simpa using sStep_natural f n d k

theorem natN_aux (n d k k' : ℕ) (ek : k' = k + 1)
    (h : triObj E n d k' = triObj E n d (k + 1)) (h' : triObj E' n d k' = triObj E' n d (k + 1)) :
    (eqToHom h ≫ sigmaStep E n d k) ≫ triObjMap f (n + 1) d k =
      triObjMap f n d k' ≫ (eqToHom h' ≫ sigmaStep E' n d k) := by
  subst ek
  simpa using sigmaStep_natural f n d k

theorem mTrans_natural (q : ℤ) (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) :
    mTrans E q n m hn hm ≫ triMap f q n (m + 1) = triMap f q n m ≫ mTrans E' q n m hn hm := by
  obtain ⟨h1, e1⟩ : ∃ h : triObj E n (triDeg q m + 1) (m - n + 1) = triG E q n (m + 1),
      mTrans E q n m hn hm = sStep E n (triDeg q m) (m - n) ≫ eqToHom h :=
    ⟨by unfold triG; rw [triDeg_succ (hn.trans hm)]; congr 1; omega, rfl⟩
  obtain ⟨h2, e2⟩ : ∃ h : triObj E' n (triDeg q m + 1) (m - n + 1) = triG E' q n (m + 1),
      mTrans E' q n m hn hm = sStep E' n (triDeg q m) (m - n) ≫ eqToHom h :=
    ⟨by unfold triG; rw [triDeg_succ (hn.trans hm)]; congr 1; omega, rfl⟩
  rw [e1, e2]
  exact natM_aux f n (triDeg q m) (m - n) (triDeg q (m + 1)) (m + 1 - n)
    (triDeg_succ (hn.trans hm)) (by omega) h1 h2

theorem nTrans_natural (q : ℤ) (n m : ℕ) (hm : n < m) :
    nTrans E q n m hm ≫ triMap f q (n + 1) m = triMap f q n m ≫ nTrans E' q n m hm := by
  obtain ⟨h1, e1⟩ : ∃ h : triG E q n m = triObj E n (triDeg q m) (m - (n + 1) + 1),
      nTrans E q n m hm = eqToHom h ≫ sigmaStep E n (triDeg q m) (m - (n + 1)) :=
    ⟨by unfold triG; congr 1; omega, rfl⟩
  obtain ⟨h2, e2⟩ : ∃ h : triG E' q n m = triObj E' n (triDeg q m) (m - (n + 1) + 1),
      nTrans E' q n m hm = eqToHom h ≫ sigmaStep E' n (triDeg q m) (m - (n + 1)) :=
    ⟨by unfold triG; congr 1; omega, rfl⟩
  rw [e1, e2]
  exact natN_aux f n (triDeg q m) (m - (n + 1)) (m - n) (by omega) h1 h2

theorem mIter_natural (q : ℤ) (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) :
    ∀ j : ℕ, mIter E q n m hn hm j ≫ triMap f q n (m + j) = triMap f q n m ≫ mIter E' q n m hn hm j
  | 0 => by simp [mIter]
  | j + 1 => by
    simp only [mIter, Category.assoc]
    erw [mTrans_natural f q n (m + j) hn (by omega)]
    rw [← Category.assoc, mIter_natural q n m hn hm j, Category.assoc]

theorem nIter_natural (q : ℤ) (n m : ℕ) :
    ∀ (i : ℕ) (h : n + i ≤ m), nIter E q n m i h ≫ triMap f q (n + i) m =
      triMap f q n m ≫ nIter E' q n m i h
  | 0, _ => by simp [nIter]
  | i + 1, h => by
    simp only [nIter, Category.assoc]
    erw [nTrans_natural f q (n + i) m (by omega)]
    rw [← Category.assoc, nIter_natural q n m i (by omega), Category.assoc]

theorem triMap_eqToHom (q : ℤ) (n m n' m' : ℕ) (e₁ : n = n') (e₂ : m = m')
    (h : triG E q n m = triG E q n' m') (h' : triG E' q n m = triG E' q n' m') :
    eqToHom h ≫ triMap f q n' m' = triMap f q n m ≫ eqToHom h' := by
  subst e₁ e₂; simp

theorem triTrans_natural (q : ℤ) {p p' : Tq q} (h : p ≤ p') :
    triTrans E q h ≫ triMap f q p'.1.1 p'.1.2 = triMap f q p.1.1 p.1.2 ≫ triTrans E' q h := by
  rw [triTrans_eq_path, triTrans_eq_path, Category.assoc,
    triMap_eqToHom f q _ _ _ _ (Nat.add_sub_cancel' h.1) (Nat.add_sub_cancel' h.2) _
      (by rw [Nat.add_sub_cancel' h.1, Nat.add_sub_cancel' h.2])]
  unfold path
  rw [← Category.assoc, Category.assoc (mIter _ _ _ _ _ _ _), nIter_natural, ← Category.assoc,
    mIter_natural]
  simp only [Category.assoc]

/-- **Naturality in spectra**: the actual realized maps form a natural transformation. -/
def triNat (q : ℤ) : triFunctor E q ⟶ triFunctor E' q where
  app p := triMap f q p.1.1 p.1.2
  naturality _ _ h := triTrans_natural f q (leOfHom h)

theorem triNat_app (q : ℤ) (p : Tq q) : (triNat f q).app p = triMap f q p.1.1 p.1.2 := rfl

end Natural

end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit
