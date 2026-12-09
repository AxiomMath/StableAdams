module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.SubcomplexPushout
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ReductionToTop
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.ClassifyingSpaceTransfer
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.Rigidification
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# (⋆) from a homotopy pushout of classifying spaces

`L' = N W ⊔_{∐_w Δ[1]} ∐_w J` (`lw_pushout0`, legs `wAtt0`, `wJ`, `liftW`, `jL`).
Applying `B 𝔖 = diag N((𝔖 -)_•)` gives a commutative square of classifying spaces.

* `weak_of_hpo` (generic, `SSet.{u}`): in a commutative square `f ≫ h = g ≫ k` with `g` a weak
  monomorphism, if the canonical map `pushout f g ⟶ D` is weak then `h` is weak (the cobase
  change of `g`, a trivial cofibration, is weak by the gluing lemma);
* `bsq_w`: the square `B 𝔖 wAtt0 ≫ B 𝔖 liftW = B 𝔖 wJ ≫ B 𝔖 jL`;
* **`diag_liftW_weak_of_hpo`**: `B 𝔖 liftW` is weak as soon as `B 𝔖 wJ` is a weak monomorphism
  and the square of classifying spaces is homotopy cocartesian (`pushout.desc` weak);
* **`star_of_hpo`**: (⋆) under the same two hypotheses (through `star_of_diag`).

The square is a statement about the four classifying spaces, not a claim that any fixed-degree map
is weak.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

open StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

/-- **Cobase change along a weak monomorphism, through the canonical pushout map.** -/
theorem weak_of_hpo {A C A' D : SSet.{u}} (f : A ⟶ C) (g : A ⟶ A') [Mono g]
    (hg : SSetW.IsWeakEquivalence g) (h : C ⟶ D) (k : A' ⟶ D) (w : f ≫ h = g ≫ k)
    (hd : SSetW.IsWeakEquivalence (pushout.desc h k w)) : SSetW.IsWeakEquivalence h := by
  have hs : IsPushout (𝟙 A) f f (𝟙 C) := IsPushout.of_horiz_isIso ⟨by simp⟩
  have hinl : SSetW.IsWeakEquivalence (pushout.inl f g) :=
    SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout hs (IsPushout.of_hasPushout f g).flip (𝟙 A) g (𝟙 C)
      (pushout.inl f g) (by simp) (by simp) pushout.condition (by simp)
      (SSetW.isWeakEquivalence_id _) hg (SSetW.isWeakEquivalence_id _)
  rw [← pushout.inl_desc h k w]
  exact hinl.comp hd

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- `B 𝔖 g` for a map of simplicial sets. -/
abbrev bS {K K' : SSet.{u}} (g : K ⟶ K') :
    Bisimplicial.diag.obj (nerveB (RigS K)) ⟶ Bisimplicial.diag.obj (nerveB (RigS K')) :=
  Bisimplicial.diag.map (nerveMapB (rigS g))

lemma bS_comp {K K' K'' : SSet.{u}} (g : K ⟶ K') (g' : K' ⟶ K'') :
    bS (g ≫ g') = bS g ≫ bS g' := by
  rw [bS, TotalMarkingReduction.rigS_comp, diag_nerveMapB_comp]

/-- **The square of classifying spaces** `B 𝔖 wAtt0 ≫ B 𝔖 liftW = B 𝔖 wJ ≫ B 𝔖 jL`. -/
lemma bsq_w : bS (TotalMarkingReduction.wAtt0 X W) ≫ bS (liftW X W) = bS (wJ X W) ≫ bS (TotalMarkingReduction.jL X W) := by
  rw [← bS_comp, ← bS_comp, (TotalMarkingReduction.lw_pushout0 X W).w]

/-- **`B 𝔖 liftW` is weak** when `B 𝔖 wJ` is a weak monomorphism and the square of classifying
spaces is homotopy cocartesian. -/
theorem diag_liftW_weak_of_hpo [Mono (bS (wJ X W))]
    (hJ : SSetW.IsWeakEquivalence (bS (wJ X W)))
    (hpo : SSetW.IsWeakEquivalence
      (pushout.desc (bS (liftW X W)) (bS (TotalMarkingReduction.jL X W)) (bsq_w X W))) :
    SSetW.IsWeakEquivalence (bS (liftW X W)) :=
  weak_of_hpo _ _ hJ _ _ (bsq_w X W) hpo

/-- **(⋆) from the homotopy pushout of classifying spaces.** -/
theorem star_of_hpo [Mono (bS (wJ X W))]
    (hJ : SSetW.IsWeakEquivalence (bS (wJ X W)))
    (hpo : SSetW.IsWeakEquivalence
      (pushout.desc (bS (liftW X W)) (bS (TotalMarkingReduction.jL X W)) (bsq_w X W)))
    (a b : SCatM (TotalMarkingReduction.tot (nerve (WC X W)))) :
    SSetW.IsWeakEquivalence ((TotalMarkingReduction.tLiftW X W).map a b) :=
  star_of_diag X W (diag_liftW_weak_of_hpo X W hJ hpo) a b

end StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
