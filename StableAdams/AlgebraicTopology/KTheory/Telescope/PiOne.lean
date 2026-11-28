module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
import StableAdams.AlgebraicTopology.KTheory.BU.SimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every loop in the telescope is null-homotopic

`Tel` is not connected, so it is not simply connected. Its fundamental group is nonetheless trivial
at every base point.

* `loop_nullhomotopic_of_fibres`: if a continuous map `f : X → D` to a discrete space has simply connected
  fibres, every loop in `X` is null-homotopic. A loop stays in one fibre because `f` is constant along it;
* **`loop_nullhomotopic_Tel`**, **`subsingleton_fundamentalGroup_Tel`**: the fibres of the virtual
  rank `Tel → ℤ` are simply connected (`simplyConnectedSpace_telFibre`), so every loop in `Tel` is
  null-homotopic and `π₁(Tel, x)` is trivial (`subsingleton_fundamentalGroup_of_loops`).
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Loops are null-homotopic when the fibres of a map to a discrete space are simply connected.** -/
theorem loop_nullhomotopic_of_fibres {X D : Type} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
    (f : C(X, D)) (hS : ∀ d, SimplyConnectedSpace {x // f x = d}) {x : X} (γ : Path x x) :
    γ.Homotopic (Path.refl x) := by
  have hc : ∀ t, f (γ t) = f x := fun t => by
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) (f.continuous.comp γ.continuous)
      (x := t) (y := 0)
    simpa using this
  have := hS (f x)
  let δ : Path (⟨x, rfl⟩ : {y // f y = f x}) ⟨x, rfl⟩ :=
    { toFun := fun t => ⟨γ t, hc t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h := (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C({y // f y = f x}, X))
  have e1 : δ.map continuous_subtype_val = γ := by ext t; rfl
  have e2 : (Path.refl (⟨x, rfl⟩ : {y // f y = f x})).map continuous_subtype_val = Path.refl x := by ext; rfl
  rw [e1, e2] at h
  exact h

/-- **Every loop in the telescope is null-homotopic.** -/
theorem loop_nullhomotopic_Tel {x : Tel} (γ : Path x x) : γ.Homotopic (Path.refl x) :=
  loop_nullhomotopic_of_fibres vrankC simplyConnectedSpace_telFibre γ

theorem subsingleton_fundamentalGroup_of_loops {X : Type} [TopologicalSpace X] {x : X}
    (h : ∀ γ : Path x x, γ.Homotopic (Path.refl x)) : Subsingleton (FundamentalGroup X x) :=
  ⟨fun a b => by
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath a)
    obtain ⟨δ, hδ⟩ := Quotient.exists_rep (FundamentalGroup.toPath b)
    refine CategoryTheory.End.ext ?_
    change FundamentalGroup.toPath a = FundamentalGroup.toPath b
    rw [← hγ, ← hδ]
    exact Quotient.sound ((h γ).trans (h δ).symm)⟩

/-- **`π₁(Tel, x) = 1` at every base point.** -/
theorem subsingleton_fundamentalGroup_Tel (x : Tel) : Subsingleton (FundamentalGroup Tel x) :=
  subsingleton_fundamentalGroup_of_loops loop_nullhomotopic_Tel

end StableAdams.ConnectiveComplexKTheory.KGeom
