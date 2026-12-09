module

public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two-out-of-three for cubical weak equivalences

**`isCubicalWeakEquivalence_of_comp_right`**: two-out-of-three for cubical weak equivalences,
cancelling the *first* factor (`h` and `g ∘ h` weak ⇒ `g` weak), via basepoint change along a path
(`basepointChange_map`).
-/

open CategoryTheory Limits Opposite
open StableAdams.ArithmeticFractureSquare.Serre
 StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Two-out-of-three, first factor -/

universe u₁ u₂ u₃ in
/-- **Two-out-of-three**: if `h` and `g ∘ h` are cubical weak equivalences, so is `g`. -/
theorem isCubicalWeakEquivalence_of_comp_right {A : Type u₁} {B : Type u₂} {C : Type u₃} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {g : C(B, C)} {h : C(A, B)} (hh : IsCubicalWeakEquivalence h)
    (hgh : IsCubicalWeakEquivalence (g.comp h)) : IsCubicalWeakEquivalence g := by
  refine ⟨fun c => ?_, fun e e' j => ?_, fun n b => ?_⟩
  · obtain ⟨a, ha⟩ := hgh.1 c
    exact ⟨h a, ha⟩
  · obtain ⟨a, ha⟩ := hh.1 e
    obtain ⟨a', ha'⟩ := hh.1 e'
    have j' : Joined ((g.comp h) a) ((g.comp h) a') :=
      ((ha.map g.continuous).trans j).trans (ha'.map g.continuous).symm
    exact (ha.symm.trans ((hgh.2.1 a a' j').map h.continuous)).trans ha'
  · obtain ⟨a, ha⟩ := hh.1 b
    let δ := ha.somePath
    have hga : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) g (rfl : g (h a) = g (h a))) := by
      have := hgh.2.2 n a
      rw [StableAdams.ArithmeticFractureSquare.Serre.homotopyGroupMap_comp] at this
      exact (Function.Bijective.of_comp_iff _ (hh.2.2 n a)).1 this
    have e : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) g (rfl : g b = g b) =
        (basepointChange (δ.map g.continuous) n) ∘
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) g (rfl : g (h a) = g (h a)) ∘ (basepointChange δ n).symm := by
      funext c
      have := basepointChange_map g δ n ((basepointChange δ n).symm c)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    rw [e]
    exact (basepointChange (δ.map g.continuous) n).bijective.comp (hga.comp (basepointChange δ n).symm.bijective)

end StableAdams.ArithmeticFractureSquare.ModP.Et
