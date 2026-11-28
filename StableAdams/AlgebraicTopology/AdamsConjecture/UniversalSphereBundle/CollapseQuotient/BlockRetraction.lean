module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.StructureMaps
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid inclusions composed with rigid retractions

* `incl_retr_inter`: for `T ⊆ A'`, `E_T ⟶ E_{A'} ⟶ E_A` equals `E_T ⟶ E_{T ∩ A} ⟶ E_A` (strict
  square of rigid inclusions and retractions);
* `incl_retr_self`: for `A ⊆ A'`, `E_A ⟶ E_{A'} ⟶ E_A` is the identity;
* `range_comp_le'` (generic): the range of a composite `f ≫ g` of simplicial maps lies in the range
  of `g`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ)

theorem incl_retr_inter {T A' : Finset (Fin n)} (A : Finset (Fin n)) (hT : T ⊆ A') :
    rigidInclGL (I := I) hT ≫ rigidRetrGL A' A =
      rigidRetrGL T (T ∩ A) ≫ rigidInclGL (Finset.inter_subset_right) := by
  refine actBar_ext _ _ (fun m e t => Prod.ext (funext fun s => Subtype.ext ?_) rfl) (fun _ _ _ => rfl)
  change (if decide (s ∈ A) then ((x0 e t).1 s).1 else sphBase (I s)) =
    (if decide (s ∈ T ∩ A) then ((x0 e t).1 s).1 else sphBase (I s))
  by_cases hsA : s ∈ A
  · by_cases hsT : s ∈ T
    · simp [hsA, hsT]
    · simp [hsA, hsT, val_eq_base_of_not_mem I hsT ((x0 e t).1 s)]
  · simp [hsA]

theorem incl_retr_self {A A' : Finset (Fin n)} (h : A ⊆ A') :
    rigidInclGL (I := I) h ≫ rigidRetrGL A' A = 𝟙 _ := by
  refine actBar_ext _ _ (fun m e t => Prod.ext (funext fun s => Subtype.ext ?_) rfl) (fun _ _ _ => rfl)
  change (if decide (s ∈ A) then ((x0 e t).1 s).1 else sphBase (I s)) = ((x0 e t).1 s).1
  by_cases hsA : s ∈ A
  · simp [hsA]
  · simp [hsA, val_eq_base_of_not_mem I hsA ((x0 e t).1 s)]

variable {A A' : Finset (Fin n)} (h : A ⊆ A') (hz : ∀ t ∈ A' \ A, I t = 0)

theorem range_comp_le' {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.Subcomplex.range (f ≫ g) ≤ SSet.Subcomplex.range g := by
  rintro k _ ⟨x, rfl⟩
  exact ⟨f.app _ x, rfl⟩

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
