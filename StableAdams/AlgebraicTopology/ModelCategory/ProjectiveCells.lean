module

public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.SaturatedClass
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.FreeDiagramAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The projective model structure on strict diagrams: generating cells

`I = {F_b ∂Δ[n] → F_b Δ[n]}` and `J = {F_b Λ^i[n] → F_b Δ[n]}` (all horns). By `F_b ⊣ ev_b`, `I`-injectives are
the objectwise trivial Kan fibrations (`I.rlp` objectwise) and `J`-injectives the objectwise Kan fibrations.
Every `J`-cofibration is objectwise anodyne (evaluation has a right adjoint built from products, which preserves
Kan fibrations), hence an objectwise weak equivalence and an `I`-cofibration.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace ProjModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory CommaRect

variable {B : Type u} [SmallCategory B]

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- **Projective horn cells** `F_b Λ^i[n+1] → F_b Δ[n+1]` (all horns). -/
def Jproj : MorphismProperty (B ⥤ SSet.{u}) :=
  ofHoms (fun x : B × (Σ n : ℕ, Fin (n + 2)) => FbMap x.1 (horn.{u} (x.2.1 + 1) x.2.2).ι)

instance : IsSmall.{u} (Jproj (B := B)) := by
  unfold Jproj
  infer_instance

instance : IsCardinalForSmallObjectArgument (Jproj (B := B)) Cardinal.aleph0.{u} where
  preservesColimit {A B' X Y} i hi f hf := by
    obtain ⟨x⟩ := hi
    infer_instance

instance : HasSmallObjectArgument.{u} (Jproj (B := B)) where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- Objectwise weak equivalences. -/
def Wobj : MorphismProperty (B ⥤ SSet.{u}) := fun _ _ f => ∀ b, SSetW.IsWeakEquivalence (f.app b)

/-- Objectwise Kan fibrations. -/
def Fobj : MorphismProperty (B ⥤ SSet.{u}) := fun _ _ f => ∀ b, J.rlp (f.app b)

/-- Objectwise `I`-injectives (trivial Kan fibrations). -/
def Tobj : MorphismProperty (B ⥤ SSet.{u}) := fun _ _ f => ∀ b, I.rlp (f.app b)

lemma fb_lift_iff (b : B) {K L : SSet.{u}} (j : K ⟶ L) {X Y : B ⥤ SSet.{u}} (q : X ⟶ Y) :
    HasLiftingProperty (FbMap b j) q ↔ HasLiftingProperty j (q.app b) :=
  (fbAdj b).hasLiftingProperty_iff j q

/-- **`I`-injectives are the objectwise trivial fibrations.** -/
lemma rlp_Ibd {X Y : B ⥤ SSet.{u}} (q : X ⟶ Y) : (Ibd (B := B)).rlp q ↔ Tobj q := by
  constructor
  · intro h b K L j hj
    obtain ⟨n⟩ := hj
    exact (fb_lift_iff b _ q).1 (h _ (ofHoms.mk (b, n)))
  · intro h K L j hj
    obtain ⟨⟨b, n⟩⟩ := hj
    exact (fb_lift_iff b _ q).2 (h b _ (ofHoms.mk n))

lemma J_mem (n : ℕ) (i : Fin (n + 2)) : J.{u} (horn.{u} (n + 1) i).ι := by
  simp only [J, iSup_iff]
  exact ⟨n, ofHoms.mk i⟩

lemma Jproj_mem (b : B) (n : ℕ) (i : Fin (n + 2)) : (Jproj (B := B)) (FbMap b (horn.{u} (n + 1) i).ι) :=
  ofHoms.mk (b, (⟨n, i⟩ : Σ n : ℕ, Fin (n + 2)))

/-- **`J`-injectives are the objectwise Kan fibrations.** -/
lemma rlp_Jproj {X Y : B ⥤ SSet.{u}} (q : X ⟶ Y) : (Jproj (B := B)).rlp q ↔ Fobj q := by
  constructor
  · intro h b K L j hj
    simp only [J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    exact (fb_lift_iff b (horn.{u} (n + 1) i).ι q).1 (h _ (Jproj_mem b n i))
  · intro h K L j hj
    obtain ⟨⟨b, n, i⟩⟩ := hj
    exact (fb_lift_iff b _ q).2 (h b _ (J_mem n i))

lemma Tobj_le_Fobj : Tobj (B := B) ≤ Fobj := fun _ _ _ h b => KanQuillen.rlp_I_le_rlp_J _ (h b)

/-- **Trivial fibrations are the `I`-injectives** (from the delivered Kan–Quillen key facts). -/
lemma Fobj_Wobj_iff {X Y : B ⥤ SSet.{u}} (q : X ⟶ Y) : (Fobj q ∧ Wobj q) ↔ Tobj q :=
  ⟨fun ⟨hf, hw⟩ b => KanQuillen.keyFacts.trivialFibration_of_fibration _ (hf b) (hw b),
    fun h => ⟨Tobj_le_Fobj _ h, fun b => KanQuillen.rlp_I_le_weakEquivalences _ (h b)⟩⟩

lemma Jproj_llp_le_Ibd_llp : (Jproj (B := B)).rlp.llp ≤ (Ibd (B := B)).rlp.llp := by
  apply antitone_llp
  intro X Y q hq
  rw [rlp_Jproj]
  exact Tobj_le_Fobj _ ((rlp_Ibd q).1 hq)

/-- The right adjoint of evaluation at `b` sends Kan fibrations to objectwise Kan fibrations. -/
lemma evalRA_Fobj (b : B) {X Y : SSet.{u}} (p : X ⟶ Y) (hp : J.rlp p) :
    Fobj ((evaluationRightAdjoint SSet.{u} b).map p) := by
  intro c
  have e : ((evaluationRightAdjoint SSet.{u} b).map p).app c = Limits.Pi.map fun _ : c ⟶ b => p := by
    refine Pi.hom_ext _ _ fun g => ?_
    exact (Pi.lift_comp_π (fun g : c ⟶ b => Pi.π (fun _ : c ⟶ b => X) g ≫ p) g).trans
      (Limits.Pi.map_π (fun _ : c ⟶ b => p) g).symm
  rw [e]
  exact MorphismProperty.limMap (W := J.rlp) _ fun _ => hp

/-- **`J`-cofibrations are objectwise anodyne.** -/
lemma Jproj_llp_app_anodyne {X Y : B ⥤ SSet.{u}} (i : X ⟶ Y) (hi : (Jproj (B := B)).rlp.llp i) (b : B) :
    anodyneExtensions.{u} (i.app b) := by
  intro E E' p hp
  have hJ : J.rlp p := (modelCategoryQuillen.fibration_iff p).1 ((HomotopicalAlgebra.fibration_iff p).2 hp)
  rw [show i.app b = ((evaluation B SSet.{u}).obj b).map i from rfl, (evaluationAdjunctionLeft SSet.{u} b).hasLiftingProperty_iff]
  exact hi _ ((rlp_Jproj _).2 (evalRA_Fobj b p hJ))

lemma Jproj_llp_le_Wobj : (Jproj (B := B)).rlp.llp ≤ Wobj := fun _ _ i hi b =>
  KanQuillen.anodyneExtensions_le_weakEquivalences _ (Jproj_llp_app_anodyne i hi b)

end ProjModel

end StableAdams.SectionedFibrationClassification
