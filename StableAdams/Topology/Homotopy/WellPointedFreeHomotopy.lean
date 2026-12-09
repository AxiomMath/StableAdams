module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointing maps out of well-pointed spaces up to free homotopy

For a well-pointed space `(A, a)` (`IsClosedHEP {a}`) and a target `Y`, every map `f` is freely
homotopic to a map sending `a` to any point joined to `f a` (`exists_pointed_homotopic`). The
homotopy extension property of `{a}` holds against test spaces in any universe (`hep_point_any`).
-/

open CategoryTheory ContinuousMap StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope
open scoped unitInterval Topology

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.ModP

section Free

variable {A : Type u} [TopologicalSpace A] {a : A} (hA : IsClosedHEP.{u} ({a} : Set A))
  {Y : Type w} [TopologicalSpace Y]

include hA in
lemma hep_point_any : IsClosedHEP.{w} ({a} : Set A) := (ndr_of_closed_hep hA).some.isClosedHEP

include hA in
/-- **Pointing a map up to free homotopy.** -/
theorem exists_pointed_homotopic (f : C(A, Y)) {y₀ : Y} (γ : Path (f a) y₀) :
    ∃ g : C(A, Y), g a = y₀ ∧ Homotopic f g := by
  have hH := (hep_point_any.{u, w} hA).2
  let H : C(({a} : Set A) × I, Y) := ⟨fun z => γ z.2, γ.continuous.comp continuous_snd⟩
  obtain ⟨G, hG0, hGa⟩ := hH Y f H (fun z => by
    obtain ⟨z, hz⟩ := z
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact γ.source)
  refine ⟨⟨fun x => G (x, 1), G.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    (hGa ⟨a, rfl⟩ 1).trans γ.target, ⟨?_⟩⟩
  exact { toFun := fun z => G (z.2, z.1)
          continuous_toFun := G.continuous.comp (continuous_snd.prodMk continuous_fst)
          map_zero_left := fun x => hG0 x
          map_one_left := fun x => rfl }

end Free

end StableAdams.ArithmeticFractureSquare.ModP
