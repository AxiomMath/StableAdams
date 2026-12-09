module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Subspectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.EnrichedAdjunction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SubspectrumToSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A levelwise criterion for zero maps of symmetric spectra

Generic support for the
scoped zero morphisms `StableAdams.IntervalObjectMappingCone.symmetricZeroMorphisms` (the zero object `F₀(*)`).
-/

open CategoryTheory Limits Simplicial

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.IntervalObjectMappingCone StableAdams.SectionedFibrationClassification.SymSp.Sub
  StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

theorem pointedSSet_terminal_subsingleton {T : PointedSSet.{0}} (h : IsTerminal T) (U : SimplexCategoryᵒᵖ) :
    Subsingleton (T.right.obj U) := by
  have hD := pointedSSet_isTerminalOfIsInitial
    (Under.mkIdInitial : IsInitial (Under.mk (𝟙 (Δ[0] : SSet.{0}))))
  let e := h.uniqueUpToIso hD
  refine ⟨fun a b => ?_⟩
  have key : ∀ c : T.right.obj U, e.inv.right.app U (e.hom.right.app U c) = c := fun c =>
    congrArg (fun φ : T ⟶ T => φ.right.app U c) e.hom_inv_id
  rw [← key a, ← key b]
  congr 1
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- **A map of symmetric spectra that is levelwise the base point is zero.** -/
theorem eq_zero_of_pt {E F : SymmetricSpectrum} (f : E ⟶ F)
    (h : ∀ n U x, (lev n f).app U x = pt F n U) : f = 0 := by
  have hZ := pointSpectrum_zero
  suffices f = hZ.from_ E ≫ hZ.to_ F by rw [this, hZ.eq_zero_of_src (hZ.to_ F), comp_zero]
  apply hom_ext_lev
  intro n
  ext U x
  change (lev n f).app U x = (lev n (hZ.from_ E ≫ hZ.to_ F)).app U x
  rw [h, show lev n (hZ.from_ E ≫ hZ.to_ F) = lev n (hZ.from_ E) ≫ lev n (hZ.to_ F) from (levF n).map_comp _ _]
  change pt F n U = (lev n (hZ.to_ F)).app U ((lev n (hZ.from_ E)).app U x)
  have hs := pointedSSet_terminal_subsingleton (freeZero_level_isTerminal initialIsInitial n) U
  have e : (lev n (hZ.from_ E)).app U x = pt pointSpectrum n U := hs.elim _ _
  rw [e, lev_pt]

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
