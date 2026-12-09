module

public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open Topology Set
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace StableAdams.ArithmeticFractureSquare.Serre

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private theorem map_track_end {f g : C(X,Y)} (H : f.Homotopy g) (x : X) {y : Y}
    (hy : g x = y) (δ : Path (f x) y) (h : ∀ t, H (t,x) = δ t) (n : ℕ)
    (c : HomotopyGroup (Fin n) X x) :
    basepointChange δ n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl c) = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hy c := by
  subst y
  have e : homotopyTrack H x = δ := Path.ext (funext h)
  rw [← e]
  exact basepointChange_homotopy H x n c

/-- Move the value at a well-pointed base along a prescribed path. Every
induced homotopy group map then agrees with transport along that exact path. -/
theorem rectifyBasepoint_alongPath (x : X) (hx : NDR.IsClosedHEP.{v} {x})
    (f : C(X,Y)) {y : Y} (δ : Path (f x) y) :
    ∃ (g : C(X,Y)) (hg : g x = y), f.Homotopic g ∧
      ∀ n (c : HomotopyGroup (Fin n) X x), basepointChange δ n
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl c) = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg c := by
  let h : C(({x} : Set X) × I,Y) := δ.toContinuousMap.comp ContinuousMap.snd
  obtain ⟨G,h₀,hxG⟩ := hx.2 Y f h (by rintro ⟨z,rfl⟩; exact δ.source)
  let g : C(X,Y) := G.comp (ContinuousMap.id X |>.prodMk (ContinuousMap.const X 1))
  have ht (t : I) : G (x,t) = δ t := hxG ⟨x,rfl⟩ t
  have hg : g x = y := (ht 1).trans δ.target
  let H : f.Homotopy g :=
    { toContinuousMap := G.comp ContinuousMap.prodSwap
      map_zero_left := h₀
      map_one_left := fun _ => rfl }
  exact ⟨g,hg,⟨H⟩,map_track_end H x hg δ ht⟩

end StableAdams.ArithmeticFractureSquare.Serre
