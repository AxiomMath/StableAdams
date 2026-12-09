module

public import StableAdams.Topology.MappingSpace.CubicalSphere
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic

@[expose] public section

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SuspensionSmash StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval
namespace StableAdams.PLocalPicardGroup.HomotopyExcision

noncomputable def poleToCubeSphere (n : ℕ) : C(Susp (CubeSphere n), CubeSphere (n+1)) where
  toFun := Quotient.lift (suspCyl n) fun a b h => by
    rcases h with rfl | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rfl
    · exact (suspCyl_end n a.1 (Or.inl ha)).trans (suspCyl_end n b.1 (Or.inl hb)).symm
    · exact (suspCyl_end n a.1 (Or.inr ha)).trans (suspCyl_end n b.1 (Or.inr hb)).symm
  continuous_toFun := (Susp.isQuotientMap_mk (CubeSphere n)).continuous_iff.mpr (suspCyl n).continuous

theorem poleToCubeSphere_mk (n : ℕ) (a : Cube n) (t : I) :
    poleToCubeSphere n (Susp.mk _ (sphereMk n a,t)) = sphereMk (n+1) (Fin.append a (lastCube t)) := rfl

theorem poleToCubeSphere_baseMeridian (n : ℕ) [NeZero n] (t : I) :
    poleToCubeSphere n (Susp.mk _ (sphereBase n,t)) = sphereBase (n+1) := suspCyl_base n t

theorem poleToCubeSphere_surjective (n : ℕ) : Function.Surjective (poleToCubeSphere n) := by
  intro z
  induction z using Quot.ind with
  | mk a =>
    refine ⟨Susp.mk _ (sphereMk n (fun b => a (Fin.castAdd 1 b)), a (Fin.natAdd n 0)), ?_⟩
    exact congrArg (sphereMk (n+1)) (cube_eq_append n a).symm

theorem poleToCubeSphere_base_fiber (n : ℕ) [NeZero n] (z : Susp (CubeSphere n)) :
    poleToCubeSphere n z = sphereBase (n+1) ↔ ∃ t : I, z = Susp.mk _ (sphereBase n,t) := by
  constructor
  · obtain ⟨⟨a,t⟩,rfl⟩ := Susp.mk_surjective _ z
    induction a using Quot.ind with | mk a => ?_
    intro h
    have hb := (StableAdams.ArithmeticFractureSquare.SphereDegree.sphereMk_eq_base_iff (n+1) _).mp h
    rcases (append_mem_cubeBoundary_iff a (lastCube t)).mp hb with ha | ht
    · exact ⟨t, congrArg (fun v => Susp.mk _ (v,t)) (sphereMk_boundary ha)⟩
    · rcases (lastCube_mem_iff t).mp ht with rfl | rfl
      · exact ⟨0, Susp.mk_zero_eq _ _⟩
      · exact ⟨1, Susp.mk_one_eq _ _⟩
  · rintro ⟨t,rfl⟩
    exact poleToCubeSphere_baseMeridian n t

end StableAdams.PLocalPicardGroup.HomotopyExcision
