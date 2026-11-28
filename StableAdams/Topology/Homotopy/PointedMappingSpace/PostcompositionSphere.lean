module

import all Mathlib.Basic.Real.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.Topology.MappingSpace.CubicalSphere
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Freudenthal.SuspensionTranslation
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.PLocalPicardGroup.HomotopyExcision
open TauCeti
open scoped Topology.Homotopy

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
universe u
variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
variable (n : ℕ) [NeZero n] (z : Z) (z' : Z') (g : C(Z,Z')) (hg : g z = z')
private abbrev L (f : PtMap.{u} (sphereBase n) z) := sphereLoopEquiv n z (WithGeneratedByTopology.equiv f)

private theorem loop_post (f : PtMap.{u} (sphereBase n) z) :
    L.{u} n z' (ptPost.{u} n z z' g hg f) = StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg (L.{u} n z f) := rfl

private theorem translate_post (f a : PtMap.{u} (sphereBase n) z) :
    ptPost.{u} n z z' g hg ((sphereTranslateAt.{u} n z 0 (L.{u} n z f)).toFun a) =
      (sphereTranslateAt.{u} n z' 0 (L.{u} n z' (ptPost.{u} n z z' g hg f))).toFun (ptPost.{u} n z z' g hg a) := by
  apply ptMap_ext_sphereLoop.{u}
  change L.{u} n z' _ = _
  rw [loop_post, sphereLoopEquiv_sphereTranslateAt]
  change StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg (sphereLoopEquiv n z (WithGeneratedByTopology.equiv _)) = _
  rw [sphereLoopEquiv_sphereTranslateAt, StableAdams.CubicalRelativeHomotopy.GenLoop.map_transAt]
  rfl

theorem sphereMappingPost_bijective_at (j : ℕ) [NeZero j] (f : PtMap.{u} (sphereBase n) z)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n+j)) g hg)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (ptPost.{u} n z z' g hg) (x := f) rfl) := by
  let F := ptPost.{u} n z z' g hg
  let e := sphereMapHomotopyGroupMulEquiv.{u} z n j
  let d := sphereMapHomotopyGroupMulEquiv.{u} z' n j
  let o := ptConst.{u} n z
  have hc : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (ptPost_ptConst.{u} z n z' g hg)) := by
    have sq := funext (sphereMapHomotopyGroupMulEquiv_natural.{u} z n z' g hg j)
    have E : (d : _ → _) ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map F (ptPost_ptConst.{u} z n z' g hg) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg ∘ e := sq
    have hb : Function.Bijective ((d : _ → _) ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map F (ptPost_ptConst.{u} z n z' g hg)) :=
      E ▸ h.comp e.bijective
    exact ⟨fun _ _ he => hb.injective (congrArg d he), fun b => by
      obtain ⟨a,ha⟩ := hb.surjective (d b)
      exact ⟨a,d.injective ha⟩⟩
  have h0 := (map_bijective_reanchor F o (ptPost_ptConst.{u} z n z' g hg) j).mp hc
  apply (ContinuousMap.bijective_map_iff_of_path (N := Fin j) F (joined_sphereTranslateAt_const.{u} n z 0 f).somePath).mp
  exact bijective_at_translate F _ _ (translate_post.{u} n z z' g hg f) o j h0

end StableAdams.EvenPicardSpectrum.MayRectification
