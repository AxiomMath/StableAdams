module

public import StableAdams.Topology.Homotopy.Freudenthal.SuspensionToSphere
public import StableAdams.Topology.Homotopy.Cofibration.Pushout
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.QuotientMap
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.PointSet

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SuspensionSmash StableAdams.ArithmeticFractureSquare.NDR
open scoped unitInterval
namespace StableAdams.PLocalPicardGroup.HomotopyExcision

def poleMeridian (n : ℕ) [NeZero n] : Set (Susp (CubeSphere n)) :=
  Set.range (fun t : I => Susp.mk _ (sphereBase n,t))

noncomputable def poleMeridianHomeomorph (n : ℕ) [NeZero n] : I ≃ₜ poleMeridian n where
  toFun t := ⟨Susp.mk _ (sphereBase n,t), t,rfl⟩
  invFun z := suspHeight z.val
  left_inv _ := rfl
  right_inv z := by obtain ⟨_,t,rfl⟩ := z; rfl
  continuous_toFun := ((Susp.continuous_mk _).comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := continuous_suspHeight.comp continuous_subtype_val

private theorem mem_meridian_iff (n : ℕ) [NeZero n] (z : Susp (CubeSphere n)) :
    z ∈ poleMeridian n ↔ poleToCubeSphere n z = sphereBase (n+1) := by
  rw [poleToCubeSphere_base_fiber]
  exact exists_congr fun _ => eq_comm

theorem poleToCubeSphere_injective_off_meridian (n : ℕ) [NeZero n] {a b : Susp (CubeSphere n)}
    (ha : a ∉ poleMeridian n) (hab : poleToCubeSphere n a = poleToCubeSphere n b) : a = b := by
  obtain ⟨⟨a,t⟩,rfl⟩ := Susp.mk_surjective _ a
  obtain ⟨⟨b,s⟩,rfl⟩ := Susp.mk_surjective _ b
  induction a using Quot.ind with | mk a => ?_
  induction b using Quot.ind with | mk b => ?_
  have h := StableAdams.ArithmeticFractureSquare.SphereDegreeGen.sphereMk_inj (n+1)
    (y := Fin.append a (lastCube t)) (y' := Fin.append b (lastCube s))
    (fun h => ha ((mem_meridian_iff n _).mpr (sphereMk_boundary h))) hab
  have hab' : a = b := by
    funext i
    simpa using congrFun h (Fin.castAdd 1 i)
  have ht : t = s := by simpa [lastCube] using congrFun h (Fin.natAdd n 0)
  cases hab'
  cases ht
  rfl

noncomputable def poleToCubeSphere_collapseHomeomorph (n : ℕ) [NeZero n] :
    Collapse (poleMeridian n) ≃ₜ CubeSphere (n+1) := by
  let F : C(Collapse (poleMeridian n), CubeSphere (n+1)) :=
    ⟨Quot.lift (poleToCubeSphere n) (fun a b h =>
      ((mem_meridian_iff n a).mp h.1).trans ((mem_meridian_iff n b).mp h.2).symm),
      (isQuotientMap_collapse _).continuous_iff.mpr (poleToCubeSphere n).continuous⟩
  let : CompactSpace (CubeSphere n) := Quot.compactSpace
  let : CompactSpace (Susp (CubeSphere n)) := Quotient.compactSpace
  let : CompactSpace (Collapse (poleMeridian n)) := Quot.compactSpace
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ?_) F.continuous
  constructor
  · intro a b
    induction a using Quot.ind with | mk a => ?_
    induction b using Quot.ind with | mk b => ?_
    intro h
    by_cases ha : a ∈ poleMeridian n
    · exact collapse_eq ha ((mem_meridian_iff n b).mpr (h.symm.trans ((mem_meridian_iff n a).mp ha)))
    · exact congrArg (collapse _) (poleToCubeSphere_injective_off_meridian n ha h)
  · intro y
    obtain ⟨z,hz⟩ := poleToCubeSphere_surjective n y
    exact ⟨collapse _ z,hz⟩

theorem poleToCubeSphere_collapseHomeomorph_mk (n : ℕ) [NeZero n] (z : Susp (CubeSphere n)) :
    poleToCubeSphere_collapseHomeomorph n (collapse _ z) = poleToCubeSphere n z := rfl

end StableAdams.PLocalPicardGroup.HomotopyExcision
