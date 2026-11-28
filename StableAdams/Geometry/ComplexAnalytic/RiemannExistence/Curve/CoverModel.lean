module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.CoverModelRestriction

@[expose] public section

/-!
# Proper maps and weak local compactness

`weaklyLocallyCompactSpace_of_isProperMap`: a space with a proper map to a weakly locally compact
space is weakly locally compact.
-/

noncomputable section

open Set Topology Filter Polynomial
open scoped ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- Proper maps to weakly locally compact spaces have weakly locally compact domains. -/
lemma weaklyLocallyCompactSpace_of_isProperMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace Y] {f : X → Y} (hf : IsProperMap f) : WeaklyLocallyCompactSpace X :=
  ⟨fun x => by
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (f x)
    exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, hf.continuous.continuousAt.preimage_mem_nhds hKn⟩⟩

variable {S : Finset ℂ} {A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
  [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A] [IsIntegrallyClosed A]
  [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R] [Algebra (AS S) R]
  [IsScalarTower ℂ (AS S) R] [Algebra ℂ[X] R] [IsScalarTower ℂ[X] A R] [IsScalarTower ℂ[X] (AS S) R]
  [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] [IsLocalization.Away (algebraMap ℂ[X] A (gS S)) R]

end Artin

end StableAdams.EtaleHomotopyType
