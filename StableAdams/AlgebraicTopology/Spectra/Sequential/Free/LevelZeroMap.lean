module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.LevelZero
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
universe u
noncomputable section
namespace StableAdams.FreeSequentialSpectra
open PtSSet StableAdams.SequentialMappingCone.SequentialCone

def leftMap {K L : PtSSet.{u}} (f : K ⟶ L) (n : ℕ) :
    leftLevel K n ⟶ leftLevel L n :=
  Nat.rec (motive := fun n ↦ leftLevel K n ⟶ leftLevel L n)
    f (fun _ g ↦ smashMap (𝟙 ptCircle) g) n

def freeZeroMap {K L : PtSSet.{u}} (f : K ⟶ L) : freeZero K ⟶ freeZero L where
  f n := leftMap f n
  comm n := by
    change 𝟙 _ ≫ smashMap (𝟙 ptCircle) (leftMap f n) =
      smashMap (𝟙 ptCircle) (leftMap f n) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

abbrev literalSphere : Spectrum.{u} := freeZero (plus.obj (Δ[0] : SSet.{u}))

theorem literalSphere_zero :
    literalSphere.{u}.E 0 = plus.obj (Δ[0] : SSet.{u}) := rfl

theorem freeZeroMap_zero {K L : PtSSet.{u}} (f : K ⟶ L) :
    (freeZeroMap f).f 0 = f := rfl

theorem freeZeroMap_succ {K L : PtSSet.{u}} (f : K ⟶ L) (n : ℕ) :
    (freeZeroMap f).f (n + 1) = smashMap (𝟙 ptCircle) ((freeZeroMap f).f n) := rfl

end StableAdams.FreeSequentialSpectra
