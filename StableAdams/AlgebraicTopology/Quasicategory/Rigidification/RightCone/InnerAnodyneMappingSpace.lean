module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
public import StableAdams.AlgebraicTopology.SimplicialNerve.FullSubcategory
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.GadgetBar
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CostructuredArrow
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.RightMappingSpace
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionInnerAnodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Inner anodyne maps between quasicategories are weak on right mapping spaces

* `ia_mono`: inner anodyne extensions are monomorphisms;
* **`ia_vertex_surj`**: an inner anodyne extension is surjective on vertices (lift against the
  inner fibration given by the full simplicial subset on the image vertices);
* **`ia_catEquiv`**: an inner anodyne extension between quasicategories has a `J`-homotopy inverse
  (core restriction is a trivial fibration, `CoreRes.cr_rlp_mono`, then the core tests);
* **`rmapPost_weak_of_ia`**: it is weak on every right mapping space `Map^R(a, b)`;
* `wcontr_rmap_iff_of_ia`: weak contractibility of `Map^R` transfers along it.
-/

open CategoryTheory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

variable {A B : SSet.{u}}

/-- Inner anodyne extensions are monomorphisms. -/
lemma ia_mono {i : A ⟶ B} (hi : innerAnodyneExtensions i) : Mono i :=
  KanQuillen.anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)

lemma vtx_vtx (v : B _⦋0⦌) (j : Fin 1) : CoherentNerveFullSubcategory.vtx v j = v := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ j).op v = v
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.const_eq_id, op_id,
    Functor.map_id_apply]

/-- **Inner anodyne extensions are surjective on vertices.** -/
theorem ia_vertex_surj {i : A ⟶ B} (hi : innerAnodyneExtensions i) (b : B _⦋0⦌) :
    ∃ a, i.app _ a = b := by
  let S : B _⦋0⦌ → Prop := fun v => ∃ a, i.app _ a = v
  have hF : StableAdams.SectionedFibrationClassification.CTest.IsFull (CoherentNerveFullSubcategory.fullSub S) := by
    intro U σ h k
    have := h k 0
    rwa [vtx_vtx] at this
  have : InnerFibration (𝟙 B) := ⟨innerFibrations.id_mem B⟩
  have hfib : InnerFibration (CoherentNerveFullSubcategory.fullSub S).ι := by
    have := JInverseRightMappingSpace.innerFibration_full (𝟙 B) hF
    rwa [Category.comp_id] at this
  have : HasLiftingProperty i (CoherentNerveFullSubcategory.fullSub S).ι := hi _ hfib.mem
  have sq : CommSq (CoherentNerveFullSubcategory.fullSub_lift S i fun a => ⟨a, rfl⟩) i (CoherentNerveFullSubcategory.fullSub S).ι (𝟙 B) :=
    ⟨by rw [CoherentNerveFullSubcategory.fullSub_lift_ι, Category.comp_id]⟩
  have hmem := ((sq.lift).app _ b).2 0
  rw [vtx_vtx] at hmem
  have e : ((sq.lift).app _ b).1 = b := congrArg (fun g => g.app _ b) sq.fac_right
  rwa [e] at hmem

/-- **An inner anodyne extension between quasicategories has a `J`-homotopy inverse.** -/
theorem ia_catEquiv [A.Quasicategory] [B.Quasicategory] (i : A ⟶ B)
    (hi : innerAnodyneExtensions i) : StableAdams.SectionedFibrationClassification.CET.T2 i := by
  have : Mono i := ia_mono hi
  refine StableAdams.SectionedFibrationClassification.CET.t4_t2 i (StableAdams.SectionedFibrationClassification.CET.t3_t4 i fun D _ => ?_)
  exact (StableAdams.SectionedFibrationClassification.KQ.trivialFibration_of_rlp_mono _
    (StableAdams.SectionedFibrationClassification.CoreRes.cr_rlp_mono D i hi (ia_vertex_surj hi))).2

/-- **An inner anodyne extension between quasicategories is weak on right mapping spaces.** -/
theorem rmapPost_weak_of_ia [A.Quasicategory] [B.Quasicategory] (i : A ⟶ B)
    (hi : innerAnodyneExtensions i) (a b : A _⦋0⦌) :
    SSetW.IsWeakEquivalence (StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost i a b) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := ia_catEquiv i hi
  have hm := JInverseRightMappingSpace.mapR_weak_of_jInverse i g H₁ H₂ a b
  have h2 : SSetW.IsWeakEquivalence ((StableAdams.SectionedFibrationClassification.RPinch.rIso b a).hom ≫
      StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost i a b) := by
    rw [← JInverseRightMappingSpace.mapR_rIso]
    exact hm.comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) h2

/-- **Weak contractibility of right mapping spaces transfers along inner anodyne extensions
between quasicategories.** -/
theorem wcontr_rmap_iff_of_ia [A.Quasicategory] [B.Quasicategory] (i : A ⟶ B)
    (hi : innerAnodyneExtensions i) (a b : A _⦋0⦌) :
    WContr (GadgetBarConstruction.MR A a b) ↔ WContr (GadgetBarConstruction.MR B (i.app _ a) (i.app _ b)) :=
  GadgetBarConstruction.weak_iff_of_weak_source _ (rmapPost_weak_of_ia i hi a b)

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
