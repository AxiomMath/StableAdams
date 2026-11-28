module

public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.Translation
import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.LocalizationTelescope
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.McDuffSegalGroupCompletion.IntegralBar

namespace StableAdams.McDuffSegalGroupCompletion.ActionBar

variable {M G : SimplexCategoryᵒᵖ ⥤ MonCat.{1}}

/-- **The McDuff–Segal acyclicity theorem for strict simplicial monoids.** -/
theorem acyclic_bar_actVia (f : M ⟶ G) (ℓ : M.obj (op ⦋0⦌))
    (hq : QuasiIso (SSet.chainComplexMap (rTrVia f ℓ).g liftedIntegerCoefficient))
    (ha : ∀ q (y : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj (G ⋙ forget MonCat))), ∃ k,
      ∃ x : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj (M ⋙ forget MonCat)),
      (⇑(SSet.homologyMap (rTrVia f ℓ).g liftedIntegerCoefficient q))^[k] y = SSet.homologyMap (kVia f).g liftedIntegerCoefficient q x)
    (hb : ∀ q (x x' : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj (M ⋙ forget MonCat))),
      SSet.homologyMap (kVia f).g liftedIntegerCoefficient q x = SSet.homologyMap (kVia f).g liftedIntegerCoefficient q x' →
      ∃ k, (⇑(SSet.homologyMap (rTr ℓ).g liftedIntegerCoefficient q))^[k] x = (⇑(SSet.homologyMap (rTr ℓ).g liftedIntegerCoefficient q))^[k] x') :
    Acyclic (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB (actVia f))) :=
  acyclic_bar_of_telescope (rTr ℓ) (rTrVia f ℓ) (kVia f) rfl rfl (hk f ℓ) (hkX f ℓ)
    (acyclic_diag_self M) hq
    (fun p => by
      change QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight (𝟙 M) (forget MonCat)) p) liftedIntegerCoefficient)
      have e := powMap_whiskerRight_id (selfAct M) p
      erw [e]
      exact (inferInstance : QuasiIso (((SSet.chainComplexFunctor (ModuleCat.{1} (ULift.{1} ℤ))).obj liftedIntegerCoefficient).map
        (𝟙 (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset (selfAct M)) p)))))
    (quasiIso_colimMap_of_loc _ _ _ _ ha hb)

end StableAdams.McDuffSegalGroupCompletion.ActionBar
