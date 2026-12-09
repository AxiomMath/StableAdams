module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.StableEquivalence
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.FreeSpectrumColimit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The zeroth leg of a sequential colimit of `p`-local equivalences

For a sequence `D : ℕ ⥤ SymmetricSpectrum`, the natural transformation `constZero D` from the constant diagram at
`D 0` to `D` has components `D.map (0 ≤ r)`. These are the finite composites of the successor maps `D.map (r ≤ r+1)`.

* **`constZero_WJp`**: if every successor map is `WJp p`, so is every component.
* **`seq_leg_zero_WJp`**: then, for every colimit cocone `c` of `D`, the zeroth leg `c.ι.app 0` is `WJp p`. This uses
  `StableAdams.PLocalPicardGroup.FilteredStable.WJp_colimMap_filtered` on the actual filtered diagram category `ℕ` (universe `0`).
  It also uses the identification of the colimit of a constant diagram over the connected category `ℕ` with its value
  (`isColimitConstCocone`), and the factorization `c.ι.app 0 = ι₀ ≫ colimMap (constZero D) ≫ desc c`.
* **`eta_WJp_of_successor`**: the application to the localization telescope (`StableAdams.LocalizationTelescopeStages`).
  For the actual free-stage diagram `stageSing S X ⋙ F₀`, its colimit cocone
  `freeStageCocone S X` (`freeStage_isColimit`) and its literal zeroth leg `F₀ (Sing η)` (`freeStage_leg_zero`), the
  stage-successor maps are exactly `F₀ (Sing (stageIncl S X r))` (`stageSing_map_succ`). So `WJp p` of all of them gives
  `WJp p` of `F₀ (Sing η)`, for every `p` (no primality), every `S` and every raw `PtSp.{0}` `X`.

  The successor `WJp` statement is `stageIncl_WJp`; this file does not assert it.
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.PLocalPicardGroup.EtaAssembly

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp

variable (p : ℕ) (D : ℕ ⥤ SymmetricSpectrum)

/-- The natural transformation from the constant diagram at `D 0` to `D`. -/
def constZero : (Functor.const ℕ).obj (D.obj 0) ⟶ D where
  app r := D.map (homOfLE (Nat.zero_le r))
  naturality r t f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    rw [← D.map_comp]
    rfl

theorem constZero_app_zero : (constZero D).app 0 = 𝟙 _ := by
  change D.map (homOfLE (Nat.zero_le 0)) = 𝟙 _
  rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from Subsingleton.elim _ _, D.map_id]

theorem constZero_app_succ (r : ℕ) :
    (constZero D).app (r + 1) = (constZero D).app r ≫ D.map (homOfLE (Nat.le_succ r)) := by
  change D.map _ = D.map _ ≫ D.map _
  rw [← D.map_comp]
  rfl

/-- **Every component is a finite composite of successor maps, hence `WJp`.** -/
theorem constZero_WJp (hs : ∀ r, WJp p (D.map (homOfLE (Nat.le_succ r)))) (r : ℕ) :
    WJp p ((constZero D).app r) := by
  induction r with
  | zero => rw [constZero_app_zero]; exact MorphismProperty.of_isIso (WJp p) _
  | succ r ih => rw [constZero_app_succ]; exact (WJp p).comp_mem _ _ ih (hs r)

instance : IsConnected ℕ := IsFiltered.isConnected ℕ

theorem isIso_colimit_ι_const (A : SymmetricSpectrum) : IsIso (colimit.ι ((Functor.const ℕ).obj A) 0) := by
  have h := (isColimitConstCocone ℕ A).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) 0
  simp only [constCocone_ι, NatTrans.id_app, Functor.const_obj_obj, colimit.cocone_ι] at h
  rw [← h]
  exact IsIso.comp_isIso' (IsIso.id A) inferInstance

/-- **The zeroth leg of a colimit of a sequence of `p`-local equivalences is a `p`-local equivalence.** -/
theorem seq_leg_zero_WJp {c : Cocone D} (hc : IsColimit c)
    (hs : ∀ r, WJp p (D.map (homOfLE (Nat.le_succ r)))) : WJp p (c.ι.app 0) := by
  have hcm := StableAdams.PLocalPicardGroup.FilteredStable.WJp_colimMap_filtered p (constZero D) (constZero_WJp p D hs)
  have hfac : c.ι.app 0 = colimit.ι ((Functor.const ℕ).obj (D.obj 0)) 0 ≫ colimMap (constZero D) ≫
      ((colimit.isColimit D).coconePointUniqueUpToIso hc).hom := by
    rw [ι_colimMap_assoc, constZero_app_zero, Category.id_comp]
    exact ((colimit.isColimit D).comp_coconePointUniqueUpToIso_hom hc 0).symm
  have := isIso_colimit_ι_const (D.obj 0)
  rw [hfac]
  exact (WJp p).comp_mem _ _ (MorphismProperty.of_isIso (WJp p) _)
    ((WJp p).comp_mem _ _ hcm (MorphismProperty.of_isIso (WJp p) _))

open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.RetractiveCofiber.OrdinarySpanFibre StableAdams.ConnectiveComplexKTheory.CWTransport in
/-- Successor `WJp` of the actual stage inclusions gives `WJp` of the literal
`F₀ (Sing η)`. The successor statement is not asserted here. -/
theorem eta_WJp_of_successor (S : Submonoid ℤ) (X : PtSp.{0})
    (hs : ∀ r, WJp p ((freeSpectrum 0).map
      (ptMap (pointSingMap (TopCat.ofHom (stageIncl S X r)) (stageIncl_base S X r))))) :
    WJp p ((freeSpectrum 0).map (ptMap (pointSingMap (TopCat.ofHom (eta S X)) (eta_base S X)))) := by
  rw [← StableAdams.LocalizationTelescopeStages.freeStage_leg_zero]
  refine seq_leg_zero_WJp p _ (StableAdams.LocalizationTelescopeStages.freeStage_isColimit S X) fun r => ?_
  change WJp p ((freeSpectrum 0).map ((StableAdams.LocalizationTelescopeStages.stageSing S X).map (homOfLE (Nat.le_succ r))))
  rw [StableAdams.LocalizationTelescopeStages.stageSing_map_succ]
  exact hs r

end StableAdams.PLocalPicardGroup.EtaAssembly
