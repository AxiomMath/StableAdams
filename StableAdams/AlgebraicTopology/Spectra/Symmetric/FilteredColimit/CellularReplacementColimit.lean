/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.CellularReplacement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Colimits of the cellular replacement units

For every diagram `D : K ⥤ C` (no filteredness needed), the induced map of colimits
`colim D ⟶ colim (D ⋙ Q f)` of the `ω`-step replacement units has the left lifting property against all
`(ofHoms f)`-injective maps (**`colimMap_u_llp`**).

Proof: with `F n = D ⋙ Xₙ`, the Fubini isomorphism `colim_k colim_n ≅ colim_n colim_k`
(`colimitFlipCompColimIsoColimitCompColim`) identifies the map with the first coprojection of the
sequence `n ↦ colim_k (D k)ₙ`, whose transitions are colimits of one-step cell attachments
(`stepMap_llp`), hence it is a sequential composite of left-lifting maps (`omega_llp`).
-/

open CategoryTheory Limits MorphismProperty

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalPicardGroup.FilteredStable

universe w v u

variable {C : Type u} [Category.{v} C] {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i)
  [HasTerminal C] [HasPushouts C]
  [∀ {X S : C} (πX : X ⟶ S), HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f πX)) C]
  [HasColimitsOfShape ℕ C]
  {K : Type*} [Category K] [HasColimitsOfShape K C] (D : K ⥤ C)

/-- The double sequence `n ↦ D ⋙ Xₙ`. -/
abbrev Fseq : ℕ ⥤ (K ⥤ C) := seqF f ⋙ (Functor.whiskeringLeft K C C).obj D

omit [HasColimitsOfShape ℕ C] [HasColimitsOfShape K C] in
lemma Fseq_map_succ (n : ℕ) :
    (Fseq f D).map (homOfLE (Nat.le_succ n)) = Functor.whiskerLeft D (ν f n) := by
  change Functor.whiskerLeft D ((Functor.ofSequence (ν f)).map (homOfLE (Nat.le_succ n))) = _
  rw [Functor.ofSequence_map_homOfLE_succ]

omit [HasColimitsOfShape ℕ C] in
lemma Fseq_colim_map_succ (n : ℕ) :
    (Fseq f D ⋙ colim).map (homOfLE (Nat.le_succ n)) = stepMap f (D ⋙ T f n) := by
  change colimMap ((Fseq f D).map (homOfLE (Nat.le_succ n))) = _
  rw [Fseq_map_succ]
  rfl

/-- The sequence of colimits has a left-lifting first coprojection. -/
lemma ι_zero_llp : (ofHoms f).rlp.llp (colimit.ι (Fseq f D ⋙ colim) 0) :=
  omega_llp _ _ fun n => by rw [Fseq_colim_map_succ]; exact stepMap_llp f (D ⋙ T f n)

lemma colimMap_u_eq :
    colimMap (Functor.whiskerLeft D (u f)) =
      colimit.ι (Fseq f D ⋙ colim) 0 ≫ (colimitFlipCompColimIsoColimitCompColim (Fseq f D)).inv := by
  apply colimit.hom_ext
  intro k
  rw [ι_colimMap]
  exact (colimitFlipCompColimIsoColimitCompColim_ι_ι_inv (Fseq f D) k 0).symm

/-- **Colimits of the replacement units have the left lifting property.** -/
theorem colimMap_u_llp : (ofHoms f).rlp.llp (colimMap (Functor.whiskerLeft D (u f))) := by
  rw [colimMap_u_eq]
  exact (ofHoms f).rlp.llp.comp_mem _ _ (ι_zero_llp f D) (llp_of_isIso _ _)

end StableAdams.PLocalPicardGroup.FilteredStable
