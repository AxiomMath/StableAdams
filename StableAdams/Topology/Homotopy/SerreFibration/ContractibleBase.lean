module

public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial

@[expose] public section

/-!
# Fibre inclusions over contractible bases

* `subsingleton_homotopyGroup_of_contractible`: the cubical homotopy groups of a contractible space are
  trivial.
* **`fiberIncl_weak_of_contractible`**: for an ordinary Serre fibration `p : E → B` over a contractible
  base, every strict fibre inclusion is a cubical weak homotopy equivalence (components by path lifting
  and the trivial action of `π₁(B)`, positive degrees by exactness of the homotopy sequence). Empty fibres
  are allowed: then `E` is empty.
-/

open scoped unitInterval Topology Topology.Homotopy
open Set StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u v

namespace StableAdams.ConnectiveComplexKTheory.Principalization

instance subsingleton_homotopyGroup_unit (n : ℕ) : Subsingleton (HomotopyGroup (Fin n) Unit ()) :=
  ⟨fun a b => by
    induction a using Quotient.inductionOn with
    | h γ =>
    induction b using Quotient.inductionOn with
    | h γ' => exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)⟩

theorem subsingleton_homotopyGroup_of_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (x : X) : Subsingleton (HomotopyGroup (Fin n) X x) := by
  have h := (isCubicalWeakEquivalence_toUnit_of_contractible X).2.2 n x
  have : Subsingleton (HomotopyGroup (Fin n) Unit ((ContinuousMap.const X ()) x)) :=
    subsingleton_homotopyGroup_unit n
  exact h.injective.subsingleton

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- **Fibre inclusions over a contractible base are weak equivalences.** -/
theorem fiberIncl_weak_of_contractible [ContractibleSpace B] (hp : IsSerreFibration p) (b : B) :
    IsCubicalWeakEquivalence (fiberIncl p b) := by
  refine ⟨fun y => ?_, fun x x' hxx => ?_, fun n x => ⟨fun c c' hcc => ?_, fun α => ?_⟩⟩
  · obtain ⟨γ⟩ := (PathConnectedSpace.joined (p y) b)
    obtain ⟨L, hL0, hpL⟩ := hp 0 (ContinuousMap.const _ y)
      ⟨fun q => γ q.2, γ.continuous.comp continuous_snd⟩ fun _ => γ.source
    have hb : p (L (Fin.elim0, 1)) = b := by
      have := DFunLike.congr_fun hpL (Fin.elim0, 1); simpa using this
    refine ⟨⟨L (Fin.elim0, 1), hb⟩, ?_⟩
    have hs : L (Fin.elim0, 0) = y := hL0 Fin.elim0
    exact Joined.symm ⟨{ toFun := fun t => L (Fin.elim0, t)
                         continuous_toFun := L.continuous.comp (continuous_const.prodMk continuous_id)
                         source' := hs
                         target' := rfl }⟩
  · obtain ⟨g, hg⟩ := (joined_iff_exists_liftAct hp x x x').1 hxx
    have := subsingleton_homotopyGroup_of_contractible B 1 b
    rw [Subsingleton.elim g 1, liftAct_one] at hg
    exact (pt0_eq_iff x x x').1 hg
  · obtain ⟨g, hg⟩ := (map_fiberIncl_eq_iff_exists_liftAct hp x n c c').1 hcc
    have := subsingleton_homotopyGroup_of_contractible B (n + 1) b
    rw [Subsingleton.elim g 1, liftAct_one] at hg
    exact hg
  · have := subsingleton_homotopyGroup_of_contractible B n b
    have hα : α ∈ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) p (fiber_spec x) ⁻¹'
        {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) B b)} := Subsingleton.elim _ _
    rw [← range_fiberIncl_eq hp x n] at hα
    exact hα

end StableAdams.ConnectiveComplexKTheory.Principalization
