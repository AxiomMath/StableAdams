module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CostructuredArrow
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.InnerAnodyneMappingSpace
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.RightMappingSpace
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionInnerAnodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Right mapping spaces of replacements: level reduction and inner anodyne spans

* `rmapPost_weak_of_T2`: a map of quasicategories with a `J`-inverse is weak on `Map^R`;
* `cr_comp`: core restriction is contravariantly functorial;
* **`replMapR_of_one`**: `ReplMapR` (all positive levels) follows from level `1`
  (`Lᵏ⁺² Y = L(Lᵏ⁺¹ Y)` and the unit is an inner anodyne map between quasicategories);
* **`wcontr_L_of_span`**: if `S →ⁱ Y` and `S →ʲ Q` are inner anodyne with `Q` a quasicategory, then
  `Map^R_{L Y}(ℓ i s₀, ℓ i s₁)` is weakly contractible as soon as `Map^R_Q(j s₀, j s₁)` is (the
  extension `f : Q → L Y` of `ℓ ∘ i` along `j` passes the core test by two-out-of-three).
-/

open CategoryTheory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

/-- A `J`-inverse is weak on right mapping spaces (the `MappingSpace.RMap` convention). -/
theorem rmapPost_weak_of_T2 {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B)
    (h : StableAdams.SectionedFibrationClassification.CET.T2 f) (a b : A _⦋0⦌) :
    SSetW.IsWeakEquivalence (StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost f a b) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  have hm := JInverseRightMappingSpace.mapR_weak_of_jInverse f g H₁ H₂ a b
  have h2 : SSetW.IsWeakEquivalence ((StableAdams.SectionedFibrationClassification.RPinch.rIso b a).hom ≫
      StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost f a b) := by
    rw [← JInverseRightMappingSpace.mapR_rIso]
    exact hm.comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) h2

lemma restr_comp' (D : SSet.{u}) {S Q Y : SSet.{u}} (j : S ⟶ Q) (f : Q ⟶ Y) :
    StableAdams.SectionedFibrationClassification.ProductCone.restr (X := D) (j ≫ f) =
      StableAdams.SectionedFibrationClassification.ProductCone.restr f ≫ StableAdams.SectionedFibrationClassification.ProductCone.restr j :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ => by
    let Φ' : MonoidalCategoryStruct.tensorObj Y (stdSimplex.obj U.unop) ⟶ D := Φ
    change MonoidalCategoryStruct.whiskerRight (j ≫ f) _ ≫ Φ' =
      MonoidalCategoryStruct.whiskerRight j _ ≫ MonoidalCategoryStruct.whiskerRight f _ ≫ Φ'
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc])

/-- **Core restriction is contravariantly functorial.** -/
lemma cr_comp (D : SSet.{u}) [D.Quasicategory] {S Q Y : SSet.{u}} (j : S ⟶ Q) (f : Q ⟶ Y) :
    StableAdams.SectionedFibrationClassification.CoreRes.cr D (j ≫ f) = StableAdams.SectionedFibrationClassification.CoreRes.cr D f ≫ StableAdams.SectionedFibrationClassification.CoreRes.cr D j := by
  rw [← cancel_mono (StableAdams.SectionedFibrationClassification.Core.core _).ι]
  change (StableAdams.SectionedFibrationClassification.Core.core _).ι ≫ StableAdams.SectionedFibrationClassification.ProductCone.restr (j ≫ f) =
    ((StableAdams.SectionedFibrationClassification.Core.core _).ι ≫ StableAdams.SectionedFibrationClassification.ProductCone.restr f) ≫
      StableAdams.SectionedFibrationClassification.ProductCone.restr j
  rw [restr_comp', Category.assoc]

/-- An inner anodyne map is a trivial fibration on cores. -/
lemma cr_weak_of_ia (D : SSet.{u}) [D.Quasicategory] {S Q : SSet.{u}} (j : S ⟶ Q)
    (hj : innerAnodyneExtensions j) : SSetW.IsWeakEquivalence (StableAdams.SectionedFibrationClassification.CoreRes.cr D j) := by
  have : Mono j := ia_mono hj
  exact (StableAdams.SectionedFibrationClassification.KQ.trivialFibration_of_rlp_mono _
    (StableAdams.SectionedFibrationClassification.CoreRes.cr_rlp_mono D j hj (ia_vertex_surj hj))).2

/-! ### Level reduction -/

/-- **All positive levels from level one.** -/
theorem replMapR_of_one (h : ∀ i : GIdx, WContr (SM Lq.{u} ℓq (i, 1))) : ReplMapR.{u} := by
  intro i k
  induction k with
  | zero => exact h i
  | succ k ih =>
    have : Quasicategory ((𝟭 SSet.{u}).obj (SY Lq.{u} (i, k + 1))) :=
      Lq_quasicategory (LP Lq k (GY i))
    have : Quasicategory (Lq.{u}.obj (SY Lq.{u} (i, k + 1))) := Lq_quasicategory _
    exact (wcontr_rmap_iff_of_ia (ℓq.app (SY Lq.{u} (i, k + 1))) (ℓq_innerAnodyne _) _ _).1 ih

/-! ### Inner anodyne spans -/

/-- **Contractibility of `Map^R` of a replacement from an inner anodyne span.** -/
theorem wcontr_L_of_span {S Y Q : SSet.{u}} [Q.Quasicategory] (i : S ⟶ Y) (j : S ⟶ Q)
    (hi : innerAnodyneExtensions i) (hj : innerAnodyneExtensions j) (s₀ s₁ : S _⦋0⦌)
    (hQ : WContr (MR Q (j.app _ s₀) (j.app _ s₁))) :
    WContr (MR (Lq.obj Y) ((ℓq.app Y).app _ (i.app _ s₀)) ((ℓq.app Y).app _ (i.app _ s₁))) := by
  have hk : innerAnodyneExtensions (i ≫ ℓq.app Y) :=
    innerAnodyneExtensions.comp_mem _ _ hi (ℓq_innerAnodyne Y)
  have hL : InnerFibration (terminal.from (Lq.obj Y)) :=
    (quasicategory_iff_innerFibration _).1 inferInstance
  have : HasLiftingProperty j (terminal.from (Lq.obj Y)) := hj _ hL.mem
  have sq : CommSq (i ≫ ℓq.app Y) j (terminal.from (Lq.obj Y)) (terminal.from Q) :=
    ⟨terminal.hom_ext _ _⟩
  let f : Q ⟶ Lq.obj Y := sq.lift
  have hf : j ≫ f = i ≫ ℓq.app Y := sq.fac_left
  have hT3 : StableAdams.SectionedFibrationClassification.CET.T3 f := by
    intro D _
    have h1 := cr_weak_of_ia D _ hk
    rw [← hf, cr_comp] at h1
    exact SSetW.IsWeakEquivalence.of_comp_left (cr_weak_of_ia D j hj) h1
  have hT2 := StableAdams.SectionedFibrationClassification.CET.t4_t2 f (StableAdams.SectionedFibrationClassification.CET.t3_t4 f hT3)
  have e : ∀ s, f.app _ (j.app _ s) = (ℓq.app Y).app _ (i.app _ s) := fun s =>
    congrArg (fun g : S ⟶ Lq.obj Y => g.app (op ⦋0⦌) s) hf
  have := (weak_iff_of_weak_source _ (rmapPost_weak_of_T2 f hT2 (j.app _ s₀) (j.app _ s₁))).1 hQ
  rwa [e, e] at this

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
