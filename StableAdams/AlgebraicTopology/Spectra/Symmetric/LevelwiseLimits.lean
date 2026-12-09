module

public import StableAdams.CategoryTheory.Monoidal.Mod.Limits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed

@[expose] public section

/-!
# Limits and colimits of symmetric spectra are computed levelwise
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor

local notation "𝔽" => FiniteBijection

instance : HasLimitsOfSize.{0, 0} PointedSSet.{0} := inferInstance

instance : HasColimits PointedSSet.{0} := inferInstance

instance seq_hasLimits : HasLimits SymmetricSequence.{0} :=
  Adjunction.has_limits_of_equivalence (DayFunctor.equiv 𝔽 PointedSSet.{0}).functor

instance seq_hasColimits : HasColimits SymmetricSequence.{0} :=
  Adjunction.has_colimits_of_equivalence (DayFunctor.equiv 𝔽 PointedSSet.{0}).functor

/-- The forgetful functor from spectra to symmetric sequences creates all limits. -/
noncomputable instance forget_createsLimits :
    CreatesLimits (Mod.forget (D := SymmetricSequence.{0}) SymmetricSequence.sphere) :=
  ModLim.createsLimitsOfSize _

/-- The forgetful functor from spectra to symmetric sequences creates all colimits. -/
noncomputable instance forget_createsColimits :
    CreatesColimits (Mod.forget (D := SymmetricSequence.{0}) SymmetricSequence.sphere) where
  CreatesColimitsOfShape := ModLim.createsColimitsOfShape _

instance spectrum_hasLimits : HasLimits SymmetricSpectrum :=
  hasLimits_of_hasLimits_createsLimits (Mod.forget SymmetricSequence.sphere)

instance spectrum_hasColimits : HasColimits SymmetricSpectrum :=
  hasColimits_of_hasColimits_createsColimits (Mod.forget SymmetricSequence.sphere)

instance (n : ℕ) : PreservesLimits (evSeq n) := by
  unfold evSeq; infer_instance

instance (n : ℕ) : PreservesColimits (evSeq n) := by
  unfold evSeq; infer_instance

instance (n : ℕ) : PreservesLimits (evSpectrum n) := by
  unfold evSpectrum; exact comp_preservesLimits _ _

instance (n : ℕ) : PreservesColimits (evSpectrum n) := by
  unfold evSpectrum; exact comp_preservesColimits _ _

/-- A cone of spectra is a limit iff every level is a limit of pointed simplicial sets. -/
theorem isLimit_iff_levelwise {J : Type} [SmallCategory J] {K : J ⥤ SymmetricSpectrum}
    (c : Cone K) :
    Nonempty (IsLimit c) ↔ ∀ n : ℕ, Nonempty (IsLimit ((evSpectrum n).mapCone c)) := by
  refine ⟨fun ⟨h⟩ n => ⟨isLimitOfPreserves (evSpectrum n) h⟩, fun h => ?_⟩
  refine ⟨isLimitOfReflects (Mod.forget SymmetricSequence.sphere) ?_⟩
  refine isLimitOfReflects (DayFunctor.equiv 𝔽 PointedSSet.{0}).functor ?_
  refine evaluationJointlyReflectsLimits _ fun k => ?_
  exact (h k.len).some

/-- A cocone of spectra is a colimit iff every level is a colimit of pointed simplicial sets. -/
theorem isColimit_iff_levelwise {J : Type} [SmallCategory J] {K : J ⥤ SymmetricSpectrum}
    (c : Cocone K) :
    Nonempty (IsColimit c) ↔ ∀ n : ℕ, Nonempty (IsColimit ((evSpectrum n).mapCocone c)) := by
  refine ⟨fun ⟨h⟩ n => ⟨isColimitOfPreserves (evSpectrum n) h⟩, fun h => ?_⟩
  refine ⟨isColimitOfReflects (Mod.forget SymmetricSequence.sphere) ?_⟩
  refine isColimitOfReflects (DayFunctor.equiv 𝔽 PointedSSet.{0}).functor ?_
  refine evaluationJointlyReflectsColimits _ fun k => ?_
  exact (h k.len).some

end StableAdams.SectionedFibrationClassification.SymSp
