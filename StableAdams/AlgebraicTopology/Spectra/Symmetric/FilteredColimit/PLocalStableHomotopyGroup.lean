/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.LocalSpectrum
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.StableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.LocalSpectrumNaturality
import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.WhiteheadDetection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Derived `p`-local stable groups commute with all small filtered colimits

For every small filtered `K`, every `D : K ⥤ SymmetricSpectrum` (arbitrary stages, no fibrancy, locality or
semistability) and every `q : ℤ`, with the central units `η_k : D_k ⟶ Lc p D_k`:

* `filteredUnit_WJp`: the colimit `colim D ⟶ colim (D ⋙ Lc p)` of the units is a `p`-local equivalence
  (**`WJp_colimMap_filtered`**);
* **`filteredDerivedIso`**: `π_q(U Lc p (colim D)) ≅ colim_k π_q(U Lc p D_k)`;
* **`filteredDerivedIso_ι`**: it is the canonical comparison along the stage maps `π_q(Lc ι_k)`;
* **`isColimit_piSeq_Lc_colimit`**: `LcFun p ⋙ piSeq q` preserves the colimit of `D`.
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.PLocalPicardGroup.FilteredStable

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SmashingLocalization StableAdams.PLocalPicardGroup.LocalSphere

variable (p : ℕ) {K : Type} [SmallCategory K] [IsFiltered K] (D : K ⥤ SymmetricSpectrum)

/-- The colimit of the central units. -/
abbrev filteredUnit : colimit D ⟶ colimit (D ⋙ LcFun p) :=
  colimMap (Functor.whiskerLeft D (centralUnitN p))

theorem filteredUnit_WJp : WJp p (filteredUnit p D) :=
  WJp_colimMap_filtered p _ fun k => centralUnit_WJp p (D.obj k)

/-- **Derived `p`-local groups of a filtered colimit.** -/
def filteredDerivedIso (q : ℤ) :
    (piSeq q).obj (Lc p (colimit D)) ≅ colimit ((D ⋙ LcFun p) ⋙ piSeq q) :=
  @asIso _ _ _ _ ((piSeq q).map ((LcFun p).map (filteredUnit p D)))
    ((WJp_iff_isIso_piSeq_Lc p (filteredUnit p D)).1 (filteredUnit_WJp p D) q) ≪≫
    localColimDerivedIso p (D ⋙ LcFun p) (fun k => Lc_local p (D.obj k)) q

/-- **The filtered derived isomorphism is the canonical comparison.** -/
theorem filteredDerivedIso_ι (q : ℤ) (k : K) :
    (piSeq q).map ((LcFun p).map (colimit.ι D k)) ≫ (filteredDerivedIso p D q).hom =
      colimit.ι ((D ⋙ LcFun p) ⋙ piSeq q) k := by
  have hB : ∀ i, (Jp p).rlp (terminal.from ((D ⋙ LcFun p).obj i)) := fun i => Lc_local p (D.obj i)
  have hιψ : colimit.ι D k ≫ filteredUnit p D = centralUnit p (D.obj k) ≫ colimit.ι (D ⋙ LcFun p) k :=
    ι_colimMap _ _
  have e2 := localColimDerivedIso_ι p (D ⋙ LcFun p) hB q k
  change (piSeq q).map ((LcFun p).map (colimit.ι D k)) ≫
      (piSeq q).map ((LcFun p).map (filteredUnit p D)) ≫ (localColimDerivedIso p (D ⋙ LcFun p) hB q).hom = _
  erw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hιψ, Functor.map_comp, Functor.map_comp,
    Category.assoc]
  rw [← e2]
  erw [Functor.map_comp, Category.assoc, ← Category.assoc ((piSeq q).map ((LcFun p).map (centralUnit p (D.obj k)))),
    piSeq_Lc_unit_eq]
  exact Category.assoc _ _ _

/-- **`π_q(Lc p -)` preserves all small filtered colimits.** -/
def isColimit_piSeq_Lc_colimit (q : ℤ) : IsColimit ((LcFun p ⋙ piSeq q).mapCocone (colimit.cocone D)) :=
  IsColimit.ofIsoColimit (colimit.isColimit ((D ⋙ LcFun p) ⋙ piSeq q))
    (Cocone.ext (filteredDerivedIso p D q).symm fun k =>
      (Iso.comp_inv_eq _).2 (filteredDerivedIso_ι p D q k).symm)

end StableAdams.PLocalPicardGroup.FilteredStable
