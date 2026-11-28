module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ReductionToTop
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.ClassifyingSpaceTransfer
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.FreeSimplicialCategory
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Total localizations of rigidifications from classifying spaces

For a map `g : K ⟶ K'` of simplicial sets let `T(g) = S(𝔖 g) : S(𝔖K, all) ⥤ S(𝔖K', all)` be the
total degreewise localization of the rigidification. Write `B C = diag N(C_•)` for the classifying
space of a simplicial category (`nerveB`).

* `nerveMapB_comp`: `N(F_•)` is functorial in simplicial functors;
* `diag_nerve_ell_weak`: `B(ℓ) : B 𝔖K → B S(𝔖K, all)` is weak (`nerve_degFun_lFun_weak`, through the Dwyer–Kan free map `rigFree (𝟙 K)`, levelwise in the inner
  degree);
* **`tMap_weak_of_diag`**: if `B(𝔖 g) : B 𝔖K → B 𝔖K'` is weak, then `T(g)` is homwise weak
  (two-out-of-three on the square `B ℓ ≫ B T(g) = B 𝔖g ≫ B ℓ`, then the group-completion transfer
  `weak_of_diag_nerve`, both sides having `π₀` groupoids by `pi0Gpd_SCatM`);
* **`star_of_diag`**: (⋆) from `B(𝔖 liftW)` weak.

Only nerves of localization FUNCTORS are claimed weak in a fixed degree; no fixed-degree hom map is
used.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex
  StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

section Generic

variable {C D E : Type u} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D] [Category.{u} E] [SimplicialCategory E]

lemma degFun_comp (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D E) (q : ℕ) :
    degFun (F.comp SSet.{u} G) q = degFun F q ⋙ degFun G q := rfl

/-- **`N(F_•)` is functorial.** -/
lemma nerveMapB_comp (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D E) :
    nerveMapB (F.comp SSet.{u} G) = nerveMapB F ≫ nerveMapB G := by
  ext n m x
  rfl

/-- **Classifying-space form of two-out-of-three**: `B(F ⋙ G)` and `B G` weak give `B F` weak, etc. -/
lemma diag_nerveMapB_comp (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D E) :
    Bisimplicial.diag.map (nerveMapB (F.comp SSet.{u} G)) =
      Bisimplicial.diag.map (nerveMapB F) ≫ Bisimplicial.diag.map (nerveMapB G) := by
  rw [nerveMapB_comp, Functor.map_comp]

end Generic

section Rig

/-- **`B(ℓ) : B 𝔖K → B S(𝔖K, all)` is weak.** -/
theorem diag_nerve_ell_weak (K : SSet.{u}) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB (lFun (TotalMarkingReduction.tot K)))) :=
  Diagonal.diag_weakEquivalence_of_levelwise_inner _ fun n =>
    nerve_degFun_lFun_weak (DwyerKanFreeMap.rigFree (𝟙 K) (TotalMarkingReduction.idK_surj K))
      (fun q _ _ f => TotalMarkingReduction.markL_id_all K q f) n.unop.len

/-- `T(g) = S(𝔖 g) : S(𝔖K, all) ⥤ S(𝔖K', all)`. -/
abbrev tMap {K K' : SSet.{u}} (g : K ⟶ K') :
    EnrichedFunctor SSet.{u} (SCatM (TotalMarkingReduction.tot K)) (SCatM (TotalMarkingReduction.tot K')) :=
  SMap (rigS g) (TotalMarkingReduction.markF_all _ (TotalMarkingReduction.markL_id_all K') (rigS g))

/-- **`B T(g)` is weak as soon as `B 𝔖 g` is.** -/
theorem diag_tMap_weak {K K' : SSet.{u}} (g : K ⟶ K')
    (h : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB (rigS g)))) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB (tMap.{u} g))) := by
  have e := congrArg (fun F => Bisimplicial.diag.map (nerveMapB F))
    (SMap_l (rigS g) (TotalMarkingReduction.markF_all (TotalMarkingReduction.tot K) (TotalMarkingReduction.markL_id_all K') (rigS g)))
  simp only [diag_nerveMapB_comp] at e
  have h1 : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB (lFun (TotalMarkingReduction.tot K))) ≫
      Bisimplicial.diag.map (nerveMapB (tMap.{u} g))) := by
    rw [e]
    exact h.comp (diag_nerve_ell_weak K')
  exact SSetW.IsWeakEquivalence.of_comp_right (diag_nerve_ell_weak K) h1

/-- **`T(g)` is homwise weak as soon as `B 𝔖 g : B 𝔖K → B 𝔖K'` is weak.** -/
theorem tMap_weak_of_diag {K K' : SSet.{u}} (g : K ⟶ K')
    (h : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB (rigS g))))
    (a b : SCatM (TotalMarkingReduction.tot K)) : SSetW.IsWeakEquivalence ((tMap g).map a b) :=
  weak_of_diag_nerve (tMap.{u} g)
    (pi0Gpd_SCatM (fun q _ _ f => TotalMarkingReduction.markL_id_all K q f))
    (pi0Gpd_SCatM (fun q _ _ f => TotalMarkingReduction.markL_id_all K' q f)) (diag_tMap_weak g h) a b

end Rig

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **(⋆) from the classifying spaces**: if `B 𝔖 liftW : B 𝔖(N W) → B 𝔖 L'` is weak, then
`T(liftW)` is homwise weak. -/
theorem star_of_diag
    (h : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB (rigS (liftW X W)))))
    (a b : SCatM (TotalMarkingReduction.tot (nerve (WC X W)))) :
    SSetW.IsWeakEquivalence ((TotalMarkingReduction.tLiftW X W).map a b) :=
  tMap_weak_of_diag (liftW X W) h a b

end StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
