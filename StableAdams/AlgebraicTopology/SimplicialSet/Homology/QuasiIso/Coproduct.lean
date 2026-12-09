module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.FiniteProduct
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Basic
import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.WeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.TorusCohomologyComparison
import TauCeti.Algebra.Category.ModuleCat.AB
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coproducts of chain quasi-isomorphisms of simplicial sets

`chainQI_sigmaSSetMap`: the componentwise map of degreewise tagged unions of `R`-chain quasi-isomorphisms is an
`R`-chain quasi-isomorphism (through realizations: the unit comparison `isHomologyEquiv_toTop_map`, the
realization of coproducts `realizationSigmaHom`, additivity `isHomologyEquiv_sigmaMap` and the converse unit
comparison `homologyMap_iso_of_toTop`).
-/

open CategoryTheory CategoryTheory.Limits Opposite StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (R : Type) [CommRing R]

lemma chainQI_iff_homology {K L : SSet.{0}} (f : K ⟶ L) :
    ChainQI R f ↔ ∀ n, IsIso (SSet.homologyMap f (ModuleCat.of R R) n) :=
  (quasiIso_iff _).trans (forall_congr' fun n => quasiIsoAt_iff_isIso_homologyMap _ n)

lemma isHomologyEquiv_comp' {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : StableAdams.ArithmeticFractureSquare.CubeAttachment.IsHomologyEquiv (ModuleCat.of R R) f)
    (hg : StableAdams.ArithmeticFractureSquare.CubeAttachment.IsHomologyEquiv (ModuleCat.of R R) g) :
    StableAdams.ArithmeticFractureSquare.CubeAttachment.IsHomologyEquiv (ModuleCat.of R R) (f ≫ g) := fun n => by
  have h1 := hf n
  have h2 := hg n
  change IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (f ≫ g))
    (ModuleCat.of R R)) n)
  rw [Functor.map_comp, show SSet.chainComplexMap (TopCat.toSSet.map f ≫ TopCat.toSSet.map g) (ModuleCat.of R R) =
    SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R) ≫
      SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R) from Functor.map_comp _ _ _,
    HomologicalComplex.homologyMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-- **Coproducts of chain quasi-isomorphisms are chain quasi-isomorphisms.** -/
theorem chainQI_sigmaSSetMap {I : Type} {X Y : I → SSet.{0}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, ChainQI R (f i)) : ChainQI R (sigmaSSetMap f) := by
  have hT : ∀ i, StableAdams.ArithmeticFractureSquare.CubeAttachment.IsHomologyEquiv (ModuleCat.of R R) (SSet.toTop.map (f i)) :=
    fun i => StableAdams.ArithmeticFractureSquare.DiscreteOrbit.isHomologyEquiv_toTop_map R _ ((chainQI_iff_homology R _).1 (hf i))
  have hS := StableAdams.ArithmeticFractureSquare.CubeAttachment.isHomologyEquiv_sigmaMap (ModuleCat.of R R)
    (fun i => SSet.toTop.map (f i)) hT
  have h : SSet.toTop.map (Limits.Sigma.map f) = inv (realizationSigmaHom X) ≫
      StableAdams.ArithmeticFractureSquare.CubeAttachment.sigmaMap (fun i => SSet.toTop.map (f i)) ≫ realizationSigmaHom Y := by
    rw [IsIso.eq_inv_comp, realizationSigmaHom_comp_map]
    rfl
  have hM : StableAdams.ArithmeticFractureSquare.CubeAttachment.IsHomologyEquiv (ModuleCat.of R R) (SSet.toTop.map (Limits.Sigma.map f)) := by
    rw [h]
    exact isHomologyEquiv_comp' R _ _ (StableAdams.ArithmeticFractureSquare.CubeAttachment.isHomologyEquiv_of_isIso _ _)
      (isHomologyEquiv_comp' R _ _ hS (StableAdams.ArithmeticFractureSquare.CubeAttachment.isHomologyEquiv_of_isIso _ _))
  have hq : ChainQI R (Limits.Sigma.map f) :=
    (chainQI_iff_homology R _).2 fun n => StableAdams.ArithmeticFractureSquare.FiniteFieldTorus.homologyMap_iso_of_toTop _ hM n
  rw [sigmaSSetMap_eq]
  exact chainQI_comp R (chainQI_of_isIso R _) (chainQI_comp R hq (chainQI_of_isIso R _))

end StableAdams.ArithmeticFractureSquare.PointNerve
