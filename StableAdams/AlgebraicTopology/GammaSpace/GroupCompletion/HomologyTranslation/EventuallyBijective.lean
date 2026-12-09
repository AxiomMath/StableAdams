module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory

noncomputable section
namespace StableAdams.EvenPicardSpectrum

/-- The stagewise image and equality conditions used in the stabilization argument. -/
def gradeHomologyEventual {F G : ℕ ⥤ ModuleCat.{1} (ULift.{1} ℤ)} (f : F ⟶ G) : Prop :=
  (∀ k (y : G.obj k), ∃ m, ∃ hkm : k ≤ m, ∃ x : F.obj m, G.map (homOfLE hkm) y = f.app m x) ∧
    (∀ k (x x' : F.obj k), f.app k x = f.app k x' →
      ∃ m, ∃ hkm : k ≤ m, F.map (homOfLE hkm) x = F.map (homOfLE hkm) x')

end StableAdams.EvenPicardSpectrum
