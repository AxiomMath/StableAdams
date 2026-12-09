module

public import StableAdams.AlgebraicTopology.Picard.PLocal.Basic
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FullMappingSpace
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full mapping spaces of the actual Picard fibre

The fibre over the singleton is identified with the central localization of
labelled cofibrant spectra. Taking the singleton tensor identifies its full
mapping spaces with those of the central localization of symmetric spectra.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.SectionedFibrationClassification.CoherentMapRes

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.PicardGammaSpace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.Shuffle

variable (p : ℕ)

/-- The comparison of the actual fibre with `L(Sp, W_{J_p})`. -/
def Fp : fibre p ⟶ LL (WJp p) :=
  (fibreIso p).hom ≫ LMap (fib1 (C := CofSp)) (fib1_rel (WCW (WJp p))) ≫
    LMap (ObjectProperty.ι IsCof) (incl_rel (WJp p))

theorem Fp_jInv :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    JInvPair (Fp p) := by
  letI := (pres_monoidal p).1.1
  letI : (fibre p).Quasicategory := by
    rw [fibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
  exact (JInvPair.of_iso (fibreIso p)).comp (fibre_localization p)

/-- **Full mapping spaces of the actual fibre are those of `L(Sp, W_{J_p})`.** -/
theorem fibreMap_weak (x y : (fibre p) _⦋0⦌) : SSetW.IsWeakEquivalence (fmapPost (Fp p) x y) := by
  letI := (pres_monoidal p).1.1
  letI : (fibre p).Quasicategory := by
    rw [fibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
  obtain ⟨g, ⟨A₁⟩, ⟨A₂⟩⟩ := Fp_jInv p
  exact (JInverseFullMappingSpace.fmapPost_weak_of_jInverse (Fp p) g A₁ A₂).1 x y

end StableAdams.AlgebraicPermutativeCategories.PicardCore
