module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simply connected bases of Serre fibrations

`simplyConnected_base_of_serre`: a surjective Serre fibration `p : E → B` with simply connected total
space and path-connected fibres (any two points of a fibre are joined inside that fibre) has a simply
connected base.  A loop at `b` lifts (cube test with `m = 0`) to a path in `E` ending in the fibre over
`b`; closing it up inside the fibre gives a loop in `E`, null-homotopic, whose image is homotopic to
the original loop.

`isSerreFibration_snd`, `fiberSndHomeo`: the second projection `X × Y → Y` is a Serre fibration
with fibre `X`.
-/

open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- **Simple connectivity descends along a Serre fibration with path-connected fibres.** -/
theorem simplyConnected_base_of_serre (p : C(E, B)) (hp : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p)
    (hsurj : Function.Surjective p) [SimplyConnectedSpace E]
    (hF : ∀ x y : E, p x = p y → JoinedIn (p ⁻¹' {p x}) x y) : SimplyConnectedSpace B := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hsurj.pathConnectedSpace p.continuous, fun b γ => ?_⟩
  obtain ⟨e, rfl⟩ := hsurj b
  obtain ⟨L, hL0, hpL⟩ := hp 0 (ContinuousMap.const _ e)
    ⟨fun q => γ q.2, by fun_prop⟩ (fun x => by simp)
  let x0 : StableAdams.ArithmeticFractureSquare.Serre.Cube 0 := default
  let ℓ : Path e (L (x0, 1)) :=
    { toFun := fun t => L (x0, t)
      continuous_toFun := by fun_prop
      source' := hL0 x0
      target' := rfl }
  have hpℓ : ∀ t, p (ℓ t) = γ t := fun t => congrArg (fun f => f (x0, t)) hpL
  have he : p (L (x0, 1)) = p e := by rw [show L (x0, 1) = ℓ 1 from rfl, hpℓ, γ.target]
  have hJ := hF (L (x0, 1)) e he
  let δ := hJ.somePath
  have hpδ : ∀ t, p (δ t) = p (L (x0, 1)) := fun t => hJ.somePath_mem t
  have h1 : Path.Homotopic (ℓ.trans δ) (Path.refl e) := SimplyConnectedSpace.paths_homotopic _ _
  have h2 := h1.map p
  have hmap : (ℓ.trans δ).map p.continuous = γ.trans (Path.refl (p e)) := by
    ext t
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.refl_apply]
    split_ifs
    · exact hpℓ _
    · rw [hpδ, he]
  have hrefl : (Path.refl e).map p.continuous = Path.refl (p e) := by ext; rfl
  rw [hmap, hrefl] at h2
  exact (Path.Homotopic.symm ⟨Path.Homotopy.transRefl γ⟩).trans h2

section Prod

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open StableAdams.ArithmeticFractureSquare.Serre in
/-- The second projection is a Serre fibration. -/
theorem isSerreFibration_snd : IsSerreFibration (ContinuousMap.snd : C(X × Y, Y)) := by
  intro m g H hH
  refine ⟨⟨fun q => ((g q.1).1, H q), by fun_prop⟩, fun x => ?_, ?_⟩
  · exact Prod.ext rfl ((hH x).trans rfl)
  · ext q; rfl

open StableAdams.ArithmeticFractureSquare.Serre in
/-- The fibre of the second projection over `y` is `X`. -/
def fiberSndHomeo (y : Y) : fiber (ContinuousMap.snd : C(X × Y, Y)) y ≃ₜ X where
  toFun z := z.1.1
  invFun x := ⟨(x, y), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.2.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

end Prod

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
