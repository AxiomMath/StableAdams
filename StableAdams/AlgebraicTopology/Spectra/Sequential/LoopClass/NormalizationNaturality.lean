module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Normalization
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy
open Topology StableAdams.ArithmeticFractureSquare.Serre
set_option backward.isDefEq.respectTransparency false
universe u v
noncomputable section
namespace StableAdams.MappingTorusLoopClass
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y}

theorem normalizedClass_natural (n m : ℕ) [NeZero n] [NeZero m]
    (i : Fin n) (j : Fin m) (F : C(Ω^ (Fin n) X x, Ω^ (Fin m) Y y))
    (hF : F GenLoop.const = GenLoop.const)
    (hT : ∀ a b, F (inverseTranslate n i a b) = inverseTranslate m j (F a) (F b))
    (a : Ω^ (Fin n) X x) (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) a) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map F hF (normalizedClass n i a b) =
      normalizedClass m j (F a) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map F rfl b) := by
  let p : Path (inverseTranslate m j (F a) (F a)) GenLoop.const :=
    ((backtrackPath n i a).map F.continuous).cast (hT a a).symm hF.symm
  rw [normalizedClass_with_path m j (F a) p]
  unfold normalizedClass
  rw [← basepointChange_map' F (hT a a) hF]
  apply congrArg (basepointChange p 1)
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
  exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (ContinuousMap.ext fun t => hT a t) _ _ b

theorem loopPost_inverseTranslate (n : ℕ) (i : Fin n) (g : C(X, Y)) (hg : g x = y)
    (a b : Ω^ (Fin n) X x) :
    loopPost n x y g hg (inverseTranslate n i a b) =
      inverseTranslate n i (loopPost n x y g hg a) (loopPost n x y g hg b) := by
  change StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg (GenLoop.transAt i (GenLoop.symmAt i a) b) = _
  rw [StableAdams.CubicalRelativeHomotopy.GenLoop.map_transAt, StableAdams.CubicalRelativeHomotopy.GenLoop.map_symmAt]
  rfl

theorem normalizedClass_post (n : ℕ) [NeZero n] (i : Fin n) (g : C(X, Y)) (hg : g x = y)
    (a : Ω^ (Fin n) X x) (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) a) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (loopPost n x y g hg) (loopPost_const x n y g hg)
      (normalizedClass n i a b) =
      normalizedClass n i (loopPost n x y g hg a)
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (loopPost n x y g hg) rfl b) :=
  normalizedClass_natural n n i i _ (loopPost_const x n y g hg)
    (loopPost_inverseTranslate n i g hg) a b

end StableAdams.MappingTorusLoopClass
