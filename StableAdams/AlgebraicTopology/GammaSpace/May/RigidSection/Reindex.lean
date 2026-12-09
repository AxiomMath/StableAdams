module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.RestrictedCategory
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Lowering and reindexing functors of the restricted rigid categories

For continuous fixed-smash action data `P` and a grade `I` on a finite linearly ordered pointed
set `A`, the restricted rigid internal categories `rigidK P I S` are related by
continuous internal functors, all obtained by restriction:

* `KSub.restrictF`, `KSub.inclF`, `KSub.coRestrictF`: generic restriction / inclusion /
  corestriction of continuous internal functors to full internal subcategories;
* `resetEnrK S`: the reset `r_S` as a continuous internal endofunctor of `enrK P I`
  (`resetMor_ident`, `resetMor_comp`);
* **`lowerK S`**: `r_S : 𝓜_I^± → 𝓜_I^{±,S}` (lowering), and `lowerK_incl_ob`, `lowerK_incl_mor`: it
  retracts the inclusion;
* **`reindexRigidK d b₀ S`**: the literal restricted pointed inverse image
  `𝓜_I^{±,S}(A) → 𝓜_{d_* I}^{±, d_I S}(B)` (`reindexOb_fix`, image `RigidSubset.image`);
* the mixed squares: **`reindex_lower_ob`/`_mor`** (`d^* ∘ r_S = r_{d_I S} ∘ d^*`,
  `reindexOb_resetFwd`/`reindexMor_resetMor`).

No inversion or separation hypothesis is used; the topology is the inverse-pair one.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.SectionedFibrationClassification.KBar Topology

universe u

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

namespace KSub

variable {A B : KArrowCat.{u}}

/-- Restriction of a continuous internal functor to full internal subcategories. -/
def restrictF (F : KArrowFunctor A B) {s : Set A.Ob} {t : Set B.Ob} (hs hm ht hn)
    (hst : ∀ a ∈ s, F.obMap a ∈ t) : KArrowFunctor (fullSubSp A s hs hm) (fullSubSp B t ht hn) where
  obMap a := ⟨F.obMap a.1, hst _ a.2⟩
  morMap f := ⟨F.morMap f.1, by rw [F.src_morMap]; exact hst _ f.2.1,
    by rw [F.tgt_morMap]; exact hst _ f.2.2⟩
  continuous_obMap := (F.continuous_obMap.comp continuous_subtype_val).subtype_mk _
  continuous_morMap := (F.continuous_morMap.comp continuous_subtype_val).subtype_mk _
  src_morMap f := Subtype.ext (F.src_morMap f.1)
  tgt_morMap f := Subtype.ext (F.tgt_morMap f.1)
  morMap_ident a := Subtype.ext (F.morMap_ident a.1)
  morMap_comp f g h := Subtype.ext (F.morMap_comp f.1 g.1 _)

/-- The identity continuous internal functor. -/
def idF (A : KArrowCat.{u}) : KArrowFunctor A A where
  obMap a := a
  morMap f := f
  continuous_obMap := continuous_id
  continuous_morMap := continuous_id
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- The inclusion of a full internal subcategory. -/
def inclF (s : Set A.Ob) (hs hm) : KArrowFunctor (fullSubSp A s hs hm) A where
  obMap a := a.1
  morMap f := f.1
  continuous_obMap := continuous_subtype_val
  continuous_morMap := continuous_subtype_val
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- Corestriction of a continuous internal functor landing in a set of objects. -/
def coRestrictF (F : KArrowFunctor A B) {t : Set B.Ob} (ht hn) (hall : ∀ a, F.obMap a ∈ t) :
    KArrowFunctor A (fullSubSp B t ht hn) where
  obMap a := ⟨F.obMap a, hall a⟩
  morMap f := ⟨F.morMap f, by rw [F.src_morMap]; exact hall _,
    by rw [F.tgt_morMap]; exact hall _⟩
  continuous_obMap := F.continuous_obMap.subtype_mk _
  continuous_morMap := F.continuous_morMap.subtype_mk _
  src_morMap f := Subtype.ext (F.src_morMap f)
  tgt_morMap f := Subtype.ext (F.tgt_morMap f)
  morMap_ident a := Subtype.ext (F.morMap_ident a)
  morMap_comp f g h := Subtype.ext (F.morMap_comp f g _)

end KSub

open KSub

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  {I : NatGrade A a₀}

variable (P I) in
/-- **The reset `r_S` as a continuous internal endofunctor of `𝓜_I^±(A)`.** -/
def resetEnrK (S : RigidSubset A a₀) : KArrowFunctor (enrK P I) (enrK P I) where
  obMap := resetEnr S
  morMap := resetEnrMor S
  continuous_obMap := continuous_resetEnr S
  continuous_morMap := continuous_resetEnrMor S
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := resetMor_ident S (show FwdOb P I from a)
  morMap_comp f g h := resetMor_comp S (show FwdMor P I from f) (show FwdMor P I from g) h _

omit [LinearOrder A] [Fintype A] in
theorem rInter_self (S : RigidSubset A a₀) : rInter S S = S :=
  RigidSubset.ext (Finset.inter_self _)

omit [LinearOrder A] [Fintype A] in
theorem rInter_of_subset {S T : RigidSubset A a₀} (h : S.carrier ⊆ T.carrier) : rInter T S = S :=
  RigidSubset.ext (Finset.inter_eq_right.2 h)

omit [LinearOrder A] [Fintype A] in
/-- `r_S` lands in the `S`-rigid objects. -/
theorem resetEnr_mem (S : RigidSubset A a₀) (a : EnrOb P I) : resetEnr S a ∈ rigidObSet P I S := by
  change resetFwd S (resetFwd S (show FwdOb P I from a)) = resetFwd S (show FwdOb P I from a)
  rw [resetFwd_resetFwd, rInter_self]

variable (P I) in
/-- **Lowering** `r_S : 𝓜_I^±(A) → 𝓜_I^{±,S}(A)`. -/
def lowerK (S : RigidSubset A a₀) : KArrowFunctor (enrK P I) (rigidK P I S) :=
  coRestrictF (resetEnrK P I S) _ _ (resetEnr_mem S)

/-- `r_S` retracts the inclusion of `𝓜_I^{±,S}`, on objects. -/
theorem lowerK_incl_ob (S : RigidSubset A a₀) (a : (rigidK P I S).Ob) :
    (lowerK P I S).obMap a.1 = a := Subtype.ext a.2

/-- `r_S` retracts the inclusion of `𝓜_I^{±,S}`, on arrows. -/
theorem lowerK_incl_mor (S : RigidSubset A a₀) (f : (rigidK P I S).Mor) :
    (lowerK P I S).morMap f.1 = f := by
  refine Subtype.ext ?_
  change resetEnrMor S f.1 = f.1
  have key : toMorSp (resetEnrMor S f.1) = toMorSp f.1 :=
    congrArg₂ (fun (a : EnrOb P I) (o : LabCoord P I) => (show MorSp P I from
      ((show ObCoordT P I from toSp a), ((o.1, fun T => show UnitsP _ from o.2 T) : LabCoordT P I))))
      f.2.1 (outCoord_resetMor S (show FwdMor P I from f.1))
  exact (fromMorSp_toMorSp _).symm.trans ((congrArg fromMorSp key).trans (fromMorSp_toMorSp _))

/-! ### Restricted reindexing and the mixed squares -/

section Reindex

variable {B : Type} [DecidableEq B] [LinearOrder B] [Fintype B] (d : A → B) (b₀ : B)

variable (P I) in
/-- **The literal restricted pointed inverse image**
`d^* : 𝓜_I^{±,S}(A) → 𝓜_{d_* I}^{±, d_I S}(B)`. -/
def reindexRigidK (S : RigidSubset A a₀) :
    KArrowFunctor (rigidK P I S) (rigidK P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S)) :=
  restrictF (reindexEnrK d b₀ rfl) _ _ _ _ fun a ha => reindexOb_fix d b₀ S a ha

/-- **Mixed square (objects)**: `d^* ∘ r_S = r_{d_I S} ∘ d^*`. -/
theorem reindex_lower_ob (S : RigidSubset A a₀) (a : EnrOb P I) :
    (reindexRigidK P I d b₀ S).obMap ((lowerK P I S).obMap a) =
      (lowerK P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S)).obMap
        ((reindexEnrK (P := P) d b₀ rfl).obMap a) :=
  Subtype.ext (reindexOb_resetFwd d b₀ S (show FwdOb P I from a))

/-- **Mixed square (arrows)**: `d^* ∘ r_S = r_{d_I S} ∘ d^*`. -/
theorem reindex_lower_mor (S : RigidSubset A a₀) (f : EnrMor P I) :
    (reindexRigidK P I d b₀ S).morMap ((lowerK P I S).morMap f) =
      (lowerK P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S)).morMap
        ((reindexEnrK (P := P) d b₀ rfl).morMap f) :=
  Subtype.ext (reindexMor_resetMor d b₀ S (show FwdMor P I from f))

end Reindex

end StableAdams.ConnectiveComplexKTheory.ForwardMay
