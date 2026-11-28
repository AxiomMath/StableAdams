module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationHomologyEquiv
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.Postnikov.EvenHomotopy.FiberInclusionInjective
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.HomologyMapULift
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.PostnikovFibers StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
open StableAdams.ArithmeticFractureSquare.BKCompleteness TauCeti TensorProduct

noncomputable section
namespace StableAdams.RankOneFiberDegree

private theorem surj_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A,B)) (g : C(B,C)) (k : ℕ) (a : A)
    (hf : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) f (rfl : f a = _)))
    (hg : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) g (rfl : g (f a) = _))) :
    Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) (g.comp f) (rfl : g (f a) = _)) := by
  intro w
  obtain ⟨v,rfl⟩ := hg w
  obtain ⟨u,rfl⟩ := hf v
  exact ⟨u,(StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g rfl f rfl u).symm⟩

theorem postnikovEven_liftedSphericalClass {Z : Type} [TopologicalSpace Z]
    [SimplyConnectedSpace Z] {z : Z} (hZ : HasPointedCWType Z z)
    (hab : ∀ a b : HomotopyGroup.Pi 1 Z z, a*b = b*a)
    (hEven : ∀ j, Nonempty (HomotopyGroup.Pi (2*j+2) Z z ≃* Multiplicative ℤ))
    (hOdd : ∀ j, Subsingleton (HomotopyGroup.Pi (2*j+3) Z z)) (k : ℕ) : HasRationalSphericalClass (TopCat.of (ULift.{1} Z)) (2*k) := by
  let i := TopCat.ofHom (fibIncl hZ hab (2*k))
  let b := fibBase hZ hab (2*k)
  let hlow := subsingleton_homotopyGroup_Fib_lt_base hZ hab (2*k)
  have hs := hasRationalSphericalClass_ulift_of_small_homologyMap i (2*k) b hlow
    (postnikovEvenFib_incl_nonzero hZ hab hEven hOdd k)
  let u := unit hZ hab (2*k+2)
  let dn := (Homeomorph.ulift : ULift.{1} Z ≃ₜ Z).toHomotopyEquiv
  let up := (Homeomorph.ulift.symm : P hZ hab (2*k+2) ≃ₜ ULift.{1} _).toHomotopyEquiv
  let _ := pathConnectedSpace_P hZ hab (2*k+2)
  let _ : PathConnectedSpace (ULift.{1} (P hZ hab (2*k+2))) := up.pathConnectedSpace
  apply hasRationalSphericalClass_of_surjective_at
    (up.toFun.comp (u.comp dn.toFun)) (2*k) (ULift.up z) _ hs
  apply surj_comp
  · apply surj_comp
    · exact ((isCubicalWeakEquivalence_of_homotopyEquiv dn).2.2 _ _).surjective
    · have hu := (bijective_map_of_eq _ (unit_base hZ hab (2*k+2))
          (bijective_map_unit hZ hab (2*k+2) (2*k+2) le_rfl)).surjective
      intro w
      obtain ⟨v, hv⟩ := hu w
      exact ⟨v, (SimplyConnectedRComparison.map_eq_sffc01 _ rfl v).symm.trans hv⟩
  · exact ((isCubicalWeakEquivalence_of_homotopyEquiv up).2.2 _ _).surjective

end StableAdams.RankOneFiberDegree
