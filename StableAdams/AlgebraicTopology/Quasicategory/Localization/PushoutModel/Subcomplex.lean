module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.NerveMarking
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ComponentsBijective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sub-simplicial set `L' = N W ∪ ⋃_w J_w ⊆ K_W` and its marking

For `X : Cat.{u, u}` and `W` multiplicative:

* `LW X W`: the sub-simplicial set of `K_W` of simplices coming from `N W` (through `N C`) or
  from one of the attached `J`'s;
* `lw_surj0`: it contains every vertex, so `markK X W = markL (LW X W).ι _` is a degreewise
  marking of `𝔖 K_W` (`markL`);
* `markF_kIn`: `𝔖(kIn) : 𝔖 N C ⥤ 𝔖 K_W` carries `𝔖 N W` into `markK`;
* `skIn = S(𝔖 kIn) : S(𝔖 N C, 𝔖 N W) ⥤ S(𝔖 K_W, 𝔖 L')`.
-/

open CategoryTheory Limits Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
  StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.SectionedFibrationClassification.QCat

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **`L' = N W ∪ ⋃_w J_w ⊆ K_W`.** -/
def LW : (KW X W).Subcomplex where
  obj n := {s | (∃ x, (kIn X W).app n ((iW X W).app n x) = s) ∨
    ∃ (w : WIdx X W) (y : J.{u}.obj n), (jIn w).app n y = s}
  map {n m} f := by
    rintro s (⟨x, rfl⟩ | ⟨w, y, rfl⟩)
    · refine Or.inl ⟨(nerve (WC X W)).map f x, ?_⟩
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    · refine Or.inr ⟨w, J.{u}.map f y, ?_⟩
      rw [NatTrans.naturality_apply]

/-- The inclusion `L' ⟶ K_W`. -/
abbrev iL : (LW X W : SSet.{u}) ⟶ KW X W := (LW X W).ι

lemma lw_surj0 : Function.Surjective ((iL X W).app (op ⦋0⦌)) := by
  intro v
  rcases kw_cases v with ⟨x, hx⟩ | ⟨w, y, hy⟩
  · obtain ⟨x', rfl⟩ := iW_surj0 X W x
    exact ⟨⟨v, Or.inl ⟨x', hx⟩⟩, rfl⟩
  · exact ⟨⟨v, Or.inr ⟨w, y, hy⟩⟩, rfl⟩

/-- **The degreewise marking `𝔖 L' ⊆ 𝔖 K_W`.** -/
def markK : DegMarking (RigS (KW X W)) := markL (iL X W) (lw_surj0 X W)

/-- `N W ⟶ L'`. -/
def liftW : nerve (WC X W) ⟶ (LW X W : SSet.{u}) :=
  SSet.Subcomplex.lift (iW X W ≫ kIn X W) (by
    rintro n _ ⟨x, rfl⟩
    exact Or.inl ⟨x, rfl⟩)

lemma liftW_iL : liftW X W ≫ iL X W = iW X W ≫ kIn X W := rfl

/-- **`𝔖(kIn)` carries `𝔖 N W` into `𝔖 L'`.** -/
theorem markF_kIn : MarkF (markN X W) (markK X W) (rigS (kIn X W)) := by
  intro q x y f hf
  obtain ⟨x0⟩ := x
  obtain ⟨y0⟩ := y
  obtain ⟨x', rfl⟩ := iW_surj0 X W x0
  obtain ⟨y', rfl⟩ := iW_surj0 X W y0
  obtain ⟨w, hw⟩ := markLq_lift (i := iW X W) (q := q)
    (f : mkO (nerve X) q ((iW X W).app _ x') ⟶ mkO (nerve X) q ((iW X W).app _ y')) hf
  change markLq (iL X W) q (((rigMap (kIn X W)).map _ _).app (op ⦋q⦌) f)
  rw [← hw]
  have e1 := eq_of_heq (fmap_heq_of_eq (rigMap_comp (iW X W) (kIn X W)) (Rig.mk x') (Rig.mk y')
    (m := op ⦋q⦌) w)
  have e2 := eq_of_heq (fmap_heq_of_eq (rigMap_comp (liftW X W) (iL X W)) (Rig.mk x') (Rig.mk y')
    (m := op ⦋q⦌) w)
  change markLq (iL X W) q
    ((((rigMap (iW X W)).comp SSet.{u} (rigMap (kIn X W))).map (Rig.mk x') (Rig.mk y')).app
      (op ⦋q⦌) w)
  rw [← e1]
  change markLq (iL X W) q (((rigMap (liftW X W ≫ iL X W)).map (Rig.mk x') (Rig.mk y')).app
      (op ⦋q⦌) w)
  rw [e2]
  exact markLq_rigMap (i := iL X W) (q := q) _ _ _

/-- **`S(𝔖 kIn) : S(𝔖 N C, 𝔖 N W) ⥤ S(𝔖 K_W, 𝔖 L')`.** -/
def skIn : EnrichedFunctor SSet.{u} (SCatM (markN X W)) (SCatM (markK X W)) :=
  SMap (rigS (kIn X W)) (markF_kIn X W)

end StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex
