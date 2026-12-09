module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.NextLevelCubeChart
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeSuspension
import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial Topology StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.GammaSpaceHomotopyTheory.Spectrum
variable (d : ℕ) [NeZero d]

private theorem collapsed {p : I × CubeSphere d} (h : InColl (sphereBase d) p) :
    suspCyl d (p.2,p.1) = sphereBase (d+1) := by
  rcases h with h | h
  · exact suspCyl_end d _ h
  · rw [h,suspCyl_base]

def reducedCubeCollapse : C(Susp (sphereBase d), CubeSphere (d+1)) where
  toFun := Quot.lift (fun p : KSpace (I × CubeSphere d) => suspCyl d (p.2,p.1))
    (fun _ _ h => (collapsed d h.1).trans (collapsed d h.2).symm)
  continuous_toFun := continuous_quot_lift _ ((suspCyl d).continuous.comp
    (continuous_swap.comp (continuous_ofKSpace _)))

def reducedCubeChart := (sphereLoopEquiv (d+1) (Susp.pt (sphereBase d))).symm
  (sAbs (sphereLoopEquiv d (sphereBase d) ⟨ContinuousMap.id _,rfl⟩))

def reducedCubeChartHomeomorph : CubeSphere (d+1) ≃ₜ Susp (sphereBase d) where
  toFun := (reducedCubeChart d).val
  invFun := reducedCubeCollapse d
  continuous_toFun := (reducedCubeChart d).val.continuous
  continuous_invFun := (reducedCubeCollapse d).continuous
  left_inv := by
    intro q
    obtain ⟨a,rfl⟩ := Quot.exists_rep q
    exact congrArg (sphereMk (d+1)) (cube_eq_append d a).symm
  right_inv := by
    intro q
    obtain ⟨p,rfl⟩ := Susp.mk_surjective _ q
    obtain ⟨t,x⟩ := (show I × CubeSphere d from p)
    obtain ⟨v,rfl⟩ := Quot.exists_rep x
    change sm _ (Fin.append v (lastCube t) (Fin.last d))
      (sphereMk d (Fin.init (Fin.append v (lastCube t)))) = _
    have h : Fin.init (Fin.append v (lastCube t)) = v := funext (Fin.append_left v (lastCube t))
    have ht : Fin.append v (lastCube t) (Fin.last d) = t := Fin.append_right v (lastCube t) 0
    rw [ht,h]
    rfl

private def suspChartHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (u : X ≃ₜ Y) (hu : u x = y) : Susp x ≃ₜ Susp y where
  toFun := Susp.map (⟨u,u.continuous⟩) hu
  invFun := Susp.map (⟨u.symm,u.symm.continuous⟩) (u.symm_apply_eq.mpr hu.symm)
  continuous_toFun := (Susp.map _ hu).continuous
  continuous_invFun := (Susp.map _ (u.symm_apply_eq.mpr hu.symm)).continuous
  left_inv := by
    intro z
    obtain ⟨p,rfl⟩ := Susp.mk_surjective _ z
    change sm x p.1 (u.symm (u p.2)) = _
    rw [u.symm_apply_apply]
    rfl
  right_inv := by
    intro z
    obtain ⟨p,rfl⟩ := Susp.mk_surjective _ z
    change sm y p.1 (u (u.symm p.2)) = _
    rw [u.apply_symm_apply]
    rfl

variable (E : Spectrum.{0}) (n : ℕ)

def nextCubeChartHomeomorph (u : CubeSphere d ≃ₜ _) (hu : u (sphereBase d) = E.rb n)
    (v : Susp (E.rb n) ≃ₜ |PtSSet.toSSet.obj (E.E (n+1))|) :
    CubeSphere (d+1) ≃ₜ |PtSSet.toSSet.obj (E.E (n+1))| :=
  ((reducedCubeChartHomeomorph d).trans (suspChartHomeomorph u hu)).trans v

theorem nextCubeChartHomeomorph_apply (u : CubeSphere d ≃ₜ _) (hu : u (sphereBase d) = E.rb n)
    (v : Susp (E.rb n) ≃ₜ |PtSSet.toSSet.obj (E.E (n+1))|) (hv : ∀ t x, v (sm (E.rb n) t x) = E.realStruct n (x,t))
    (a : CubeSphere (d+1)) :
    nextCubeChartHomeomorph d E n u hu v a =
      (E.nextCubeChart n d ⟨(⟨u,u.continuous⟩),hu⟩).val a := by
  obtain ⟨w,rfl⟩ := Quot.exists_rep a
  exact hv _ _

end StableAdams.GammaSpaceHomotopyTheory.Spectrum
