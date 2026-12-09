module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiberOfHomologyIso
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology HomotopicalAlgebra
open TauCeti
open StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison
open SSet.modelCategoryQuillen
open scoped Topology.Homotopy TensorProduct

noncomputable section

universe u

namespace StableAdams.RankOneFiberDegree

variable (R : Type u) [CommRing R] {X B : TopCat.{u}} (p : X ⟶ B)
  [Fibration (TopCat.toSSet.map p)]

section TrivialMonodromy

variable [PathConnectedSpace B] (b : B) [PathConnectedSpace (fiberTop p b)]

/-- In a split Serre fibration with trivial monodromy in degree `d`, the
first positive homology of the fibre injects into the total space. -/
theorem injective_fibreIncl_homology_of_section_of_monodromy
    (s : B ⟶ X) (hs : s ≫ p = 𝟙 B) (d : ℕ) (hd : 1 ≤ d)
    (hmon : ∀ γ : Path b b, (monodromy R d p γ).hom = 𝟙 _)
    (hF : ∀ j : ℕ, 1 ≤ j → j < d → Limits.IsZero (mathlibH R (fiberTop p b) j)) :
    Function.Injective (SSet.homologyMap (TopCat.toSSet.map (fiberTopι p b))
      (ModuleCat.of R R) d).hom := by
  have hsurj : Function.Surjective
      (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) (d + 1)).hom := by
    intro y
    refine ⟨SSet.homologyMap (TopCat.toSSet.map s) (ModuleCat.of R R) (d + 1) y, ?_⟩
    let F := (singularHomologyFunctor (ModuleCat.{u} R) (d + 1)).obj (ModuleCat.of R R)
    have eq : F.map s ≫ F.map p = 𝟙 _ := (F.map_comp s p).symm.trans
      ((congrArg F.map hs).trans (F.map_id B))
    exact congrArg (fun g : F.obj B ⟶ F.obj B => g y) eq
  have hi := injective_hcMap_fibreInclChains_of_perm R p b d hd
    hmon (permPart_eq_top_of_surjective R p b (d + 1) hsurj) hF
  let e := abutmentEquiv R (fiberTop p b) d
  intro x y hxy
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  rw [← abutmentEquiv_natural R, ← abutmentEquiv_natural R] at hxy
  exact congrArg e (hi ((abutmentEquiv R X d).injective hxy))

end TrivialMonodromy

variable [SimplyConnectedSpace B] (b : B) [PathConnectedSpace (fiberTop p b)]

end StableAdams.RankOneFiberDegree
