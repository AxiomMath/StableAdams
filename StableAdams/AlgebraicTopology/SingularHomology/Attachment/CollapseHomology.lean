module

public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.ClosedHEPRelativeHomology
import all TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import all TauCeti.Topology.Category.TopPair
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.ClosedHEPCollapseHomology

variable {B Q : Type u} [TopologicalSpace B] [TopologicalSpace Q] {A : Set B}

theorem closedPair (hA : IsClosedHEP.{u} A) : ClosedPair (TopCat.ofHom (incl A)) :=
  ⟨hA.1.isClosedEmbedding_subtypeVal, hA.2⟩

abbrev pairs (hA : IsClosedHEP.{u} A) (_ : PUnit.{u+1}) := closedPair hA

abbrev pointMaps (_ : PUnit.{u+1}) : C(A, PUnit.{u+1}) := ContinuousMap.const _ .unit

abbrev Attachment (hA : IsClosedHEP.{u} A) :=
  CatAttach (isEmbedding_of_closedPair (pairs hA)) (pointMaps (A := A))

def cell (hA : IsClosedHEP.{u} A) : C(B, Attachment hA) :=
  catInCell (isEmbedding_of_closedPair (pairs hA)) pointMaps default

def point (hA : IsClosedHEP.{u} A) : Attachment hA :=
  catInBase (isEmbedding_of_closedPair (pairs hA)) pointMaps .unit

theorem cell_mem (hA : IsClosedHEP.{u} A) {b : B} (hb : b ∈ A) :
    cell hA b = point hA :=
  catInCell_j (isEmbedding_of_closedPair (pairs hA)) pointMaps default ⟨b, hb⟩

variable (hA : IsClosedHEP.{u} A) (q : C(B, Q)) (a₀ : A)
  (hq : IsQuotientMap q) (heq : ∀ b b', q b = q b' ↔ b = b' ∨ b ∈ A ∧ b' ∈ A)

def toModel : C(Attachment hA, Q) :=
  catAttachDesc (isEmbedding_of_closedPair (pairs hA)) pointMaps
    (ContinuousMap.const _ (q a₀)) (fun _ ↦ q) fun _ z ↦
      (heq z a₀).2 (Or.inr ⟨z.2, a₀.2⟩)

theorem toModel_cell (b : B) : toModel hA q a₀ heq (cell hA b) = q b := rfl

theorem toModel_point : toModel hA q a₀ heq (point hA) = q a₀ := rfl

def fromModelFun (y : Q) : Attachment hA := cell hA (hq.surjective y).choose

include heq in
theorem fromModelFun_q (b : B) : fromModelFun hA q hq (q b) = cell hA b := by
  have h := (hq.surjective (q b)).choose_spec
  rcases (heq _ _).1 h with e | ⟨h₁, h₂⟩
  · exact congrArg (cell hA) e
  · exact (cell_mem hA h₁).trans (cell_mem hA h₂).symm

def fromModel : C(Q, Attachment hA) where
  toFun := fromModelFun hA q hq
  continuous_toFun := hq.continuous_iff.2 <|
    (cell hA).continuous.congr fun b ↦ (fromModelFun_q hA q hq heq b).symm

def modelHomeo : Attachment hA ≃ₜ Q where
  toFun := toModel hA q a₀ heq
  invFun := fromModel hA q hq heq
  left_inv x := by
    induction x using catAttach_induction with
    | hB i b => exact fromModelFun_q hA q hq heq b
    | hX x =>
      cases x
      exact (fromModelFun_q hA q hq heq a₀).trans (cell_mem hA a₀.2)
  right_inv y := (hq.surjective y).choose_spec
  continuous_toFun := (toModel hA q a₀ heq).continuous
  continuous_invFun := (fromModel hA q hq heq).continuous

def pairMap : TopPair.ofSubset (X := TopCat.of B) A ⟶
    TopPair.ofSubset (X := TopCat.of Q) {q a₀} :=
  TopPair.ofSubsetMap (TopCat.ofHom q) fun b hb ↦
    (heq b a₀).2 (Or.inr ⟨hb, a₀.2⟩)

def attachmentPairMap : attachPair (pairs hA) pointMaps ⟶
    TopPair.ofSubset (X := TopCat.of Q) {q a₀} :=
  TopPair.ofHom (TopCat.ofHom (modelHomeo hA q a₀ hq heq))
    (TopCat.ofHom (ContinuousMap.const _ ⟨q a₀, rfl⟩)) (by ext x; cases x; rfl)

instance isIso_attachmentPairMap : IsIso (attachmentPairMap hA q a₀ hq heq) := by
  have : IsIso (TopPair.Hom.fst (attachmentPairMap hA q a₀ hq heq)) :=
    (TopCat.isoOfHomeo (X := TopCat.of (Attachment hA)) (Y := TopCat.of Q)
      (modelHomeo hA q a₀ hq heq)).isIso_hom
  apply TopPair.isIso_of_isIso_fst_of_surjective_snd
  rintro ⟨y, hy⟩
  exact ⟨.unit, Subtype.ext hy.symm⟩

theorem cellMap_attachmentPairMap :
    cellMap (pairs hA) pointMaps default ≫ attachmentPairMap hA q a₀ hq heq =
      pairMap q a₀ heq :=
  TopPair.hom_ext_of_fst _ (by ext b; rfl)

include hA hq in
theorem isIso_pairMap {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
    [HasExactColimitsOfShape (Discrete PUnit.{u+1}) C] (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (pairMap q a₀ heq) R n) := by
  erw [← cellMap_attachmentPairMap hA q a₀ hq heq, TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso' (isIso_cellMap_unique (pairs hA) (pointMaps (A := A)) R n)
    (isIso_singularHomologyMap_of_isIso (attachmentPairMap hA q a₀ hq heq) R n)

end StableAdams.ArithmeticFractureSquare.ClosedHEPCollapseHomology
