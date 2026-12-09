module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.StableInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SequentialDerivedCoequalizer
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval WalkingParallelPair
open StableAdams.SequentialMappingCone.SequentialCone

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

set_option backward.isDefEq.respectTransparency false

private abbrev down : AsSmall.{1} Iterates ⥤ Iterates := AsSmall.down

private theorem intertwines_power {E D : Spectrum.{1}} (f : End E) (g : End D) (e : E ⟶ D)
    (h : f.asHom ≫ e = e ≫ g.asHom) (n : ℕ) : (f ^ n).asHom ≫ e = e ≫ (g ^ n).asHom := by
  induction n with
  | zero =>
    change (𝟙 E) ≫ e = e ≫ (𝟙 D)
    rw [Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change ((f ^ n).asHom ≫ f.asHom) ≫ e = e ≫ (g ^ n).asHom ≫ g.asHom
    rw [Category.assoc, h, ← Category.assoc, ih, Category.assoc]

variable {B C : GammaSpace.{1}} (f : B ⟶ B) (g : C ⟶ C) (e : B ⟶ C) (h : f ≫ e = e ≫ g)

local notation "F" => iterateDiagram (GammaSpace.nablaMap f)
local notation "G" => iterateDiagram (GammaSpace.nablaMap g)

/-- A strict equivariant Γ map intertwines every nonnegative iterate. -/
def gammaIterateDiagramMap : F ⟶ G where
  app _ := GammaSpace.nablaMap e
  naturality _ _ a := intertwines_power (.of (GammaSpace.nablaMap f)) (.of (GammaSpace.nablaMap g)) _
    (nabla_square f g e h) (Multiplicative.toAdd a)

def gammaActionBarMap : barSpectrum (down ⋙ F) ⟶ barSpectrum (down ⋙ G) :=
  barSpectrumMap (Functor.whiskerLeft down (gammaIterateDiagramMap f g e h))

theorem gammaActionBarMap_stableWeak
    (hw : Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap e)) :
    Spectrum.IsStableWeakEquivalence (gammaActionBarMap f g e h) :=
  iterateBarMap_stableWeak_of_objectwise (gammaIterateDiagramMap f g e h) fun _ => hw

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
