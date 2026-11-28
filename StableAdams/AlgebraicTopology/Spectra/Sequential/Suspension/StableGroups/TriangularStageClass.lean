module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.IteratedStageBoundary
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Iso
import Mathlib.CategoryTheory.Monoidal.Mon
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

variable (E : Spectrum.{u}) (q : ℤ)

abbrev triIndex (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) : Tq q := ⟨(n, m), hn, hm⟩

theorem triFunctor_mStep (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) :
    (triFunctor E q).map (homOfLE (show triIndex q n m hn hm ≤
      triIndex q n (m + 1) hn (by omega) from ⟨le_rfl, Nat.le_succ _⟩)) =
      mTrans E q n m hn hm := by
  change triTrans E q (show triIndex q n m hn hm ≤
    triIndex q n (m + 1) hn (by omega) from ⟨le_rfl, Nat.le_succ _⟩) = _
  rw [triTrans_eq_path]
  have key : ∀ (i j : ℕ) (ei : i = 0) (ej : j = 1) (hh : n + i ≤ m + j)
      (ee : triG E q (n + i) (m + j) = triG E q n (m + 1)),
      path E q n m hn hm i j hh ≫ eqToHom ee = mTrans E q n m hn hm := by
    intro i j ei ej hh ee
    subst i j
    simp [path, mIter, nIter]
  exact key _ _ (Nat.sub_self n) (by change m + 1 - m = 1; omega) _ _

def typedTriClass (n m d k : ℕ) (hn : triN q ≤ n) (hm : n ≤ m)
    (hd : triDeg q m = d) (hk : m - n = k) :
    triObj E n d k ⟶ E.stableHomotopyGroup q :=
  eqToHom (by change triObj E n d k = triG E q n m; unfold triG; rw [hd, hk]) ≫
    colimit.ι (triFunctor E q) (triIndex q n m hn hm) ≫ (triColimIso E q).hom

theorem mTrans_cast (n m d k : ℕ) (hn : triN q ≤ n) (hm : n ≤ m)
    (hd : triDeg q m = d) (hk : m - n = k)
    (e₀ : triObj E n d k = triG E q n m)
    (e₁ : triObj E n (d + 1) (k + 1) = triG E q n (m + 1)) :
    eqToHom e₀ ≫ mTrans E q n m hn hm = sStep E n d k ≫ eqToHom e₁ := by
  subst d k
  simp only [mTrans, triG, eqToHom_refl, Category.id_comp]

theorem typedTriClass_step (n m d k : ℕ) (hn : triN q ≤ n) (hm : n ≤ m)
    (hd : triDeg q m = d) (hk : m - n = k)
    (hd₁ : triDeg q (m + 1) = d + 1) (hk₁ : m + 1 - n = k + 1) :
    sStep E n d k ≫ typedTriClass E q n (m + 1) (d + 1) (k + 1) hn (by omega) hd₁ hk₁ =
      typedTriClass E q n m d k hn hm hd hk := by
  unfold typedTriClass
  rw [← Category.assoc, ← mTrans_cast E q n m d k hn hm hd hk]
  rw [Category.assoc, ← triFunctor_mStep E q n m hn hm, colimit.w_assoc]

theorem typedTriClass_iter (n t : ℕ) (hn : triN q ≤ n) (ht : triDeg q n = t)
    (a : triObj E n t 0) (k : ℕ) (hd : triDeg q (n + k) = t + k) :
    typedTriClass E q n (n + k) (t + k) k hn (by omega) hd (by omega)
      (absStageIter E n t a k) =
      typedTriClass E q n n t 0 hn le_rfl ht (Nat.sub_self _) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd' : triDeg q (n + k) = t + k := by
      have hs := triDeg_succ (hn.trans (Nat.le_add_right n k))
      have : n + (k + 1) = (n + k) + 1 := by omega
      rw [this, hs] at hd
      omega
    have hs := typedTriClass_step E q n (n + k) (t + k) k hn (by omega) hd'
      (by omega) (by simpa [Nat.add_assoc] using hd) (by omega)
    exact (ConcreteCategory.congr_hom hs (absStageIter E n t a k)).trans (ih hd')

end StableAdams.SequentialMappingCone.OrderedStableSuspension
