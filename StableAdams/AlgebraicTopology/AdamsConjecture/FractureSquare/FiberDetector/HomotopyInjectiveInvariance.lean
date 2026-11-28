module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.FiberHomologyMonoInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree

private abbrev DetectsPi {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (f : C(X,Y)) := ∀ x, Function.Injective (homotopyGroupMap (Fin k) f x)

private theorem detectsPi_comp_equiv {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (k : ℕ) (f : C(X,Y)) (g : C(Y,Z))
    (hf : Serre.IsCubicalWeakEquivalence f) : DetectsPi k (g.comp f) ↔ DetectsPi k g := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := hf.1 y
    let path := hx.somePath
    have hc := h x
    rw [homotopyGroupMap_comp] at hc
    have hi : Function.Injective (homotopyGroupMap (Fin k) g (f x)) := by
      intro a b hab
      obtain ⟨v, rfl⟩ := (hf.2.2 k x).surjective a
      obtain ⟨w, rfl⟩ := (hf.2.2 k x).surjective b
      exact congrArg _ (hc hab)
    have ht : Function.Injective (homotopyGroupMap (Fin k) g y ∘ changeBasePt k path) := by
      rw [homotopyGroupMap_comp_changeBasePt]
      exact (bijective_changeBasePt _ _).injective.comp hi
    intro v w hv
    obtain ⟨a, rfl⟩ := (bijective_changeBasePt k path).surjective v
    obtain ⟨b, rfl⟩ := (bijective_changeBasePt k path).surjective w
    exact congrArg _ (ht hv)
  · intro h x
    rw [homotopyGroupMap_comp]
    exact (h _).comp (hf.2.2 k x).injective

/-- Detection on all points is invariant under the specified AFS square.
The weak equivalence on the fracture sections supplies the path-component
representatives needed for the forward implication. -/
theorem afsSectionPi_injective_iff {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (sq : a ≫ κ' = κ ≫ b)
    (ha : RigSObj.IsEquiv a) (hAFS : RigSObj.IsEquiv (afsHom a b sq))
    (k n : ℕ) (J : Vec n) (S : RS n) :
    (∀ x, Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k)
      (realizedAFSRationalProjection κ n J S).hom (x := x) rfl)) ↔
    (∀ x, Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k)
      (realizedAFSRationalProjection κ' n J S).hom (x := x) rfl)) := by
  let f := (realizedSectionMap (afsHom a b sq) n J S).hom
  let g := (rationalSourceSectionMap a n J S).hom
  let P := (realizedAFSRationalProjection κ n J S).hom
  let Q := (realizedAFSRationalProjection κ' n J S).hom
  have hf := StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (hAFS n J S)
  have hg := rationalSourceSectionMap_weak_of_isEquiv a ha n J S
  have hsq : Q.comp f = g.comp P := congrArg TopCat.Hom.hom
    (realizedAFSRationalProjection_natural a b sq n J S)
  change DetectsPi k P ↔ DetectsPi k Q
  rw [← detectsPi_comp_equiv k f Q hf, hsq]
  constructor
  · intro h x
    rw [homotopyGroupMap_comp]
    exact (hg.2.2 k _).injective.comp (h x)
  · intro h x
    have hc := h x
    rw [homotopyGroupMap_comp] at hc
    exact Function.Injective.of_comp hc

end StableAdams.RankOneFiberDegree
