module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Base changes of residue fields are reduced

`isReduced_tensor_residueField`: let `B` be integral and of finite type over `A`, with residue
fields of characteristic zero, and `𝔓` a prime of `B`. For every field `F` over `A`,
`F ⊗_A κ(𝔓)` is reduced.

The extension `κ(𝔓) / κ(𝔓 ∩ A)` is algebraic, hence separable in characteristic zero, hence
formally unramified. `A → κ(𝔓 ∩ A)` is formally unramified (a localization followed by a quotient).
Base change to `F` keeps the result formally unramified and essentially of finite type, so it is
reduced (`Algebra.FormallyUnramified.isReduced_of_field`).
-/

noncomputable section

open TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
  [Algebra.FiniteType A B] [Algebra ℚ A]

/-- **Base changes of residue fields to fields are reduced.** -/
theorem isReduced_tensor_residueField (𝔓 : Ideal B) [𝔓.IsPrime] (F : Type) [Field F]
    [Algebra A F] : IsReduced (F ⊗[A] 𝔓.ResidueField) := by
  set p := 𝔓.under A
  haveI : 𝔓.LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p 𝔓
  haveI : IsScalarTower A p.ResidueField 𝔓.ResidueField := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField,
      IsScalarTower.algebraMap_apply A B 𝔓.ResidueField,
      IsScalarTower.algebraMap_apply B (Localization.AtPrime 𝔓) 𝔓.ResidueField]
    change _ = IsLocalRing.ResidueField.map _ _
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.ResidueField.map_residue]
    congr 1
    exact (Localization.localRingHom_to_map p 𝔓 (algebraMap A B) Ideal.LiesOver.over a).symm
  haveI : CharZero p.ResidueField := charZero_of_injective_algebraMap
    ((algebraMap A p.ResidueField).comp (algebraMap ℚ A)).injective
  haveI : Algebra.IsAlgebraic p.ResidueField 𝔓.ResidueField := inferInstance
  haveI : Algebra.IsSeparable p.ResidueField 𝔓.ResidueField :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyUnramified p.ResidueField 𝔓.ResidueField :=
    Algebra.FormallyUnramified.of_isSeparable _ _
  haveI : Algebra.FormallyUnramified A p.ResidueField := by
    haveI : Algebra.FormallyUnramified A (Localization.AtPrime p) :=
      Algebra.FormallyUnramified.of_isLocalization p.primeCompl
    exact Algebra.FormallyUnramified.comp A (Localization.AtPrime p) p.ResidueField
  haveI : Algebra.FormallyUnramified A 𝔓.ResidueField :=
    Algebra.FormallyUnramified.comp A p.ResidueField 𝔓.ResidueField
  haveI : Algebra.EssFiniteType A B := inferInstance
  haveI : Algebra.EssFiniteType A 𝔓.ResidueField := Algebra.EssFiniteType.comp A B _
  exact Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[A] 𝔓.ResidueField)

end AnalyticNormal

end StableAdams.EtaleHomotopyType
