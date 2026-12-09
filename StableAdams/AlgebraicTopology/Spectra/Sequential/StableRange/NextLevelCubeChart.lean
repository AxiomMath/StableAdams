module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.Topology.Homotopy.Freudenthal.MappingSpaceSuspension
import StableAdams.Topology.Homotopy.Freudenthal.SphereStableRange
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.PLocalPicardGroup.HomotopyExcision StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.GammaSpaceHomotopyTheory.Spectrum

variable (E : Spectrum.{0}) (n d : ℕ) [NeZero d]

/-- Chart on the succeeding level obtained from the spectrum structure map. -/
def nextCubeChart (u : PtMapSet (sphereBase d) (E.rb n)) :=
  (sphereLoopEquiv (d+1) (E.rb (n+1))).symm
    (E.suspLoop n d (sphereLoopEquiv d (E.rb n) u))

private theorem append_last_init {r : ℕ} (v : Cube r) (t : Set.Icc (0:ℝ) 1) :
    Fin.init (Fin.append v (lastCube t)) = v := by
  funext i
  exact Fin.append_left v (lastCube t) i

theorem spectrumSuspHom_cubeUnit_natural (s : ℕ) (u : PtMapSet (sphereBase d) (E.rb n))
    (a : HomotopyGroup (Fin (s+2)) (CubeSphere d) (sphereBase d)) :
    E.suspHom n s (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map u.val u.property a) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (E.nextCubeChart n d u).val (E.nextCubeChart n d u).property
        (cubeSuspendOnClasses (s+2) d a) := by
  obtain ⟨γ,rfl⟩ := Quotient.exists_rep a
  let f := (sphereLoopEquiv (s+2) (sphereBase d)).symm γ
  have hf : hcls γ = sphereComponentsEquiv.{0} (s+2) (sphereBase d) (ZerothHomotopy.mk (ptMk f)) := by
    change hcls γ = hcls ((sphereLoopEquiv (s+2) _) f)
    exact congrArg hcls ((sphereLoopEquiv (s+2) _).apply_symm_apply γ).symm
  change _ = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map _ _ (cubeSuspendOnClasses _ _ (hcls γ))
  rw [hf, cubeSuspendOnClasses_mk]
  apply congrArg hcls
  apply GenLoop.ext
  intro z
  let x := Fin.init z
  let t := z (Fin.last (s+2))
  have hz : z = Fin.append x (lastCube t) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (Fin.append_right x (lastCube t) 0).symm
    · exact (Fin.append_left x (lastCube t) j).symm
  change E.realStruct n (u.val (γ.val x),t) =
    (E.nextCubeChart n d u).val ((cubeSphereSuspendMap f).val (sphereMk _ z))
  obtain ⟨v,hv⟩ := Quot.exists_rep (γ.val x)
  have hv' : f.val (sphereMk _ x) = sphereMk d v := hv.symm
  rw [hz,cubeSphereSuspendMap_mk,hv',suspCyl_mk]
  change _ = E.realStruct n (u.val (sphereMk d (Fin.init (Fin.append v (lastCube t)))),
    Fin.append v (lastCube t) (Fin.last d))
  rw [append_last_init,← hv]
  have ht : Fin.append v (lastCube t) (Fin.last d) = t := Fin.append_right v (lastCube t) 0
  rw [ht]
  rfl

theorem suspHom_bijective_of_cubeCharts (s : ℕ) (u : PtMapSet (sphereBase d) (E.rb n))
    (hr : s+2 ≤ 2*d-2)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (s+2)) u.val u.property))
    (h' : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (s+3))
      (E.nextCubeChart n d u).val (E.nextCubeChart n d u).property)) :
    Function.Bijective (E.suspHom n s) := by
  apply (Function.Bijective.of_comp_iff _ h).mp
  have eqn := funext (E.spectrumSuspHom_cubeUnit_natural n d s u)
  change Function.Bijective (_ ∘ _)
  rw [show (E.suspHom n s) ∘ _ = _ ∘ _ from eqn]
  exact h'.comp (cubeSuspendOnClasses_bijective (s+2) d (by omega) hr)

end StableAdams.GammaSpaceHomotopyTheory.Spectrum
