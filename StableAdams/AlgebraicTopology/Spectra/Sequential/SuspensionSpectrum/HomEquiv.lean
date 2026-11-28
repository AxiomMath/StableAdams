module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.LevelZero
import StableAdams.AlgebraicTopology.Spectra.Sequential.Tensor.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u
noncomputable section

namespace StableAdams.SuspensionSpectrumHomEquiv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.FreeSequentialSpectra

def liftF {K : PtSSet.{u}} {E : Spectrum.{u}} (h : K ⟶ E.E 0) (n : ℕ) :
    leftLevel K n ⟶ E.E n :=
  Nat.rec (motive := fun n ↦ leftLevel K n ⟶ E.E n) h
    (fun n g ↦ smashMap (𝟙 ptCircle) g ≫ E.σ n) n

def lift {K : PtSSet.{u}} {E : Spectrum.{u}} (h : K ⟶ E.E 0) : freeZero K ⟶ E where
  f := liftF h
  comm _n := Category.id_comp _

theorem lift_zero {K : PtSSet.{u}} {E : Spectrum.{u}} (h : K ⟶ E.E 0) :
    (lift h).f 0 = h := rfl

theorem lift_unique {K : PtSSet.{u}} {E : Spectrum.{u}} (f : freeZero K ⟶ E) :
    lift (f.f 0) = f := by
  apply Spectrum.hom_ext
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change smashMap (𝟙 ptCircle) (liftF (f.f 0) n) ≫ E.σ n = f.f (n + 1)
    rw [show liftF (f.f 0) n = f.f n from ih]
    exact (f.comm n).symm.trans (Category.id_comp _)

def freeEquiv (K : PtSSet.{u}) (E : Spectrum.{u}) :
    (freeZero K ⟶ E) ≃ (K ⟶ E.E 0) where
  toFun f := f.f 0
  invFun := lift
  left_inv := lift_unique
  right_inv _ := rfl

def freeMap {K L : PtSSet.{u}} (f : K ⟶ L) : freeZero K ⟶ freeZero L := lift f

theorem freeMap_zero {K L : PtSSet.{u}} (f : K ⟶ L) : (freeMap f).f 0 = f := rfl

theorem freeMap_succ {K L : PtSSet.{u}} (f : K ⟶ L) (n : ℕ) :
    (freeMap f).f (n + 1) = smashMap (𝟙 ptCircle) ((freeMap f).f n) := by
  exact Category.comp_id _

theorem freeMap_level_weak {K L : PtSSet.{u}} (f : K ⟶ L)
    (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    IsLevelWeakEquivalence (freeMap f) := by
  intro n
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [freeMap_succ]
    exact StableAdams.TwoEdgeCircle.smash_weak ptCircle _ ih

end StableAdams.SuspensionSpectrumHomEquiv
