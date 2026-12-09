module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedInvariantMap
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The orbit map through a zigzag of Γ-endomorphisms

Kitchloo, proof of Theorem 5.11: the generator of `π₁` of the
`ψ^q`-orbits is the class of the closing loop of the mapping cylinder, and an invariant map out of
the orbits sends it to the image of that loop.

Setting. Γ-spaces with endomorphisms `(B₀, f₀)`, `(B₁, f₁)`, `(B₂, f₂)`, intertwiners
`e₀ : B₀ ⟶ B₁`, `e₂ : B₂ ⟶ B₁`, where `e₂` induces a stable weak equivalence of derived orbits, and
an `f₂`-invariant map `j : B₂ ⟶ C`.

* `pairMap`, `cylMap`: the maps of Adams pairs and of strict Γ-cylinders induced by an intertwiner;
* `zigzagOrbitMap`: the composite `orbits f₀ ⟶ orbits f₁ ⟵ orbits f₂ ⟶ C.nabla` in the stable
  homotopy category, whose last map is the invariant extension
  `endomorphismDerivedInvariant f₂ j hj`.
-/

open CategoryTheory Limits
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.SequentialDerivedCoequalizer

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

variable {B₀ B₁ B₂ C : GammaSpace.{1}}

/-- The map of Adams pairs induced by an intertwiner, in the exact form used by
`endomorphismDerivedStableEquiv_natural`. -/
abbrev pairMap {B B' : GammaSpace.{1}} (f : B ⟶ B) (f' : B' ⟶ B') (i : B ⟶ B')
    (hi : f ≫ i = i ≫ f') :
    parallelPair (𝟙 (B.nabla : Stable.{1})) (GammaSpace.nablaMap f) ⟶
      parallelPair (𝟙 (B'.nabla : Stable.{1})) (GammaSpace.nablaMap f') :=
  parallelPairHom _ _ _ _ (GammaSpace.nablaMap i) (GammaSpace.nablaMap i)
    ((Category.id_comp _).trans (Category.comp_id _).symm) (nabla_parallelMap i i hi)

/-- The induced map of strict Γ-cylinders. -/
abbrev cylMap {B B' : GammaSpace.{1}} (f : B ⟶ B) (f' : B' ⟶ B') (i : B ⟶ B')
    (hi : f ≫ i = i ≫ f') :
    gammaCylinder (𝟙 B) f ⟶ gammaCylinder (𝟙 B') f' :=
  gammaCylinderMap i i ((Category.id_comp _).trans (Category.comp_id _).symm) hi

variable (f₀ : B₀ ⟶ B₀) (f₁ : B₁ ⟶ B₁) (f₂ : B₂ ⟶ B₂) (e₀ : B₀ ⟶ B₁) (e₂ : B₂ ⟶ B₁)
  (h₀ : f₀ ≫ e₀ = e₀ ≫ f₁) (h₂ : f₂ ≫ e₂ = e₂ ≫ f₁) (j : B₂ ⟶ C) (hj : f₂ ≫ j = j)
  (hw : IsStableWeakEquivalence (derivedFunctor.map (pairMap f₂ f₁ e₂ h₂)))

/-- The zigzag orbit map `orbits f₀ ⟶ orbits f₁ ⟵ orbits f₂ ⟶ C.nabla` in the stable homotopy
category. -/
abbrev zigzagOrbitMap :
    stableQ.obj (derivedFunctor.obj (parallelPair (𝟙 (B₀.nabla : Stable.{1}))
      (GammaSpace.nablaMap f₀)) : Spectrum.{1}) ⟶ stableQ.obj (C.nabla : Spectrum.{1}) :=
  stableQ.map (derivedFunctor.map (pairMap f₀ f₁ e₀ h₀)) ≫
    (Localization.isoOfHom stableQ RelativeCategoryHammocks.stableWeakEquivalences
      (derivedFunctor.map (pairMap f₂ f₁ e₂ h₂)) hw).inv ≫
    stableQ.map (endomorphismDerivedInvariant f₂ j hj)

end StableAdams.PLocalStableAdamsConjecture.LeftLegTrace
