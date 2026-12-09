module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.Inverse
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Test-scheme points of the all-rank internal action category

For a test scheme `W`
with structure map `t : W ⟶ B`, the maps `W ⟶ O` and `W ⟶ M` over `t` into the all-rank object and
arrow schemes form a strict symmetric monoidal category: source, target, identity, composition,
unit, tensor and symmetry are composition with the internal structure maps, and every law is the
corresponding internal equation precomposed with the relevant point of a fiber product. No global
rank is imposed on a point. Precomposition with a map of test schemes is a strict functor.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (s : SimplexCategoryᵒᵖ) {W : Scheme.{0}} (t : W ⟶ B)

/-! Scheme-pullback simp lemmas stated with the instances that occur in this development (Mathlib's
general versions do not fire under `simp` here). -/

@[simp] lemma sch_lift_fst {X Y Z V : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} (a : V ⟶ X) (b : V ⟶ Y)
    (h : a ≫ f = b ≫ g) : pullback.lift a b h ≫ pullback.fst f g = a := pullback.lift_fst _ _ _

@[simp] lemma sch_lift_snd {X Y Z V : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} (a : V ⟶ X) (b : V ⟶ Y)
    (h : a ≫ f = b ≫ g) : pullback.lift a b h ≫ pullback.snd f g = b := pullback.lift_snd _ _ _

@[simp] lemma sch_lift_fst_assoc {X Y Z V U : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} (a : V ⟶ X)
    (b : V ⟶ Y) (h : a ≫ f = b ≫ g) (k : X ⟶ U) : pullback.lift a b h ≫ pullback.fst f g ≫ k = a ≫ k :=
  pullback.lift_fst_assoc _ _ _ _

@[simp] lemma sch_lift_snd_assoc {X Y Z V U : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} (a : V ⟶ X)
    (b : V ⟶ Y) (h : a ≫ f = b ≫ g) (k : Y ⟶ U) : pullback.lift a b h ≫ pullback.snd f g ≫ k = b ≫ k :=
  pullback.lift_snd_assoc _ _ _ _

lemma comp_pullbackLift {X Y Z V : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} (p : W ⟶ V) (a : V ⟶ X)
    (b : V ⟶ Y) (h : a ≫ f = b ≫ g) :
    p ≫ pullback.lift a b h = pullback.lift (p ≫ a) (p ≫ b) (by rw [Category.assoc, h, Category.assoc]) := by
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]

/-- Objects over `t`. -/
abbrev PtO : Type := {x : W ⟶ P.TO s // x ≫ P.pO s = t}

/-- Arrows over `t`. -/
abbrev PtM : Type := {f : W ⟶ P.TM s // f ≫ P.pM s = t}

variable {P s t}

/-- Source. -/
noncomputable abbrev srcW (f : P.PtM s t) : P.PtO s t := ⟨f.1 ≫ P.srcT s, by rw [Category.assoc, srcT_pO, f.2]⟩

/-- Target. -/
noncomputable abbrev tgtW (f : P.PtM s t) : P.PtO s t := ⟨f.1 ≫ P.tgtT s, by rw [Category.assoc, tgtT_pO, f.2]⟩

/-- Identity. -/
noncomputable abbrev identW (a : P.PtO s t) : P.PtM s t := ⟨a.1 ≫ P.identT s, by rw [Category.assoc, identT_pM, a.2]⟩

lemma condW {f g : P.PtM s t} (h : tgtW f = srcW g) : f.1 ≫ P.tgtT s = g.1 ≫ P.srcT s :=
  congrArg Subtype.val h

/-- Composition. -/
noncomputable abbrev compW (f g : P.PtM s t) (h : tgtW f = srcW g) : P.PtM s t :=
  ⟨pullback.lift f.1 g.1 (condW h) ≫ P.compT s, by
    rw [Category.assoc, compT_pM, pullback.lift_fst_assoc, f.2]⟩

variable (P s t) in
/-- The unit object. -/
noncomputable abbrev unitW : P.PtO s t := ⟨t ≫ P.unitT s, by rw [Category.assoc, unitT_pO, Category.comp_id]⟩

/-- Tensor of objects. -/
noncomputable abbrev tensObW (a b : P.PtO s t) : P.PtO s t :=
  ⟨pullback.lift a.1 b.1 (a.2.trans b.2.symm) ≫ P.tensO s, by
    rw [Category.assoc, tensO_pO, pullback.lift_fst_assoc, a.2]⟩

/-- Tensor of arrows. -/
noncomputable abbrev tensMorW (f g : P.PtM s t) : P.PtM s t :=
  ⟨pullback.lift f.1 g.1 (f.2.trans g.2.symm) ≫ P.tensM s, by
    rw [Category.assoc, tensM_pM, pullback.lift_fst_assoc, f.2]⟩

/-- Symmetry. -/
noncomputable abbrev symW (a b : P.PtO s t) : P.PtM s t :=
  ⟨pullback.lift a.1 b.1 (a.2.trans b.2.symm) ≫ P.symT s, by
    rw [Category.assoc, symT_pM, pullback.lift_fst_assoc, a.2]⟩

lemma tgt_identW (a : P.PtO s t) : tgtW (identW a) = a :=
  Subtype.ext (by simp [tgtW, identW, identT_tgtT])

lemma src_identW (a : P.PtO s t) : srcW (identW a) = a :=
  Subtype.ext (by simp [srcW, identW, identT_srcT])

lemma src_compW (f g : P.PtM s t) (h : tgtW f = srcW g) : srcW (compW f g h) = srcW f :=
  Subtype.ext (by
    show (pullback.lift f.1 g.1 (condW h) ≫ P.compT s) ≫ P.srcT s = f.1 ≫ P.srcT s
    rw [Category.assoc, compT_srcT, pullback.lift_fst_assoc])

lemma tgt_compW (f g : P.PtM s t) (h : tgtW f = srcW g) : tgtW (compW f g h) = tgtW g :=
  Subtype.ext (by
    show (pullback.lift f.1 g.1 (condW h) ≫ P.compT s) ≫ P.tgtT s = g.1 ≫ P.tgtT s
    rw [Category.assoc, compT_tgtT, pullback.lift_snd_assoc])

lemma ident_compW (f : P.PtM s t) : compW (identW (srcW f)) f (tgt_identW _) = f := by
  apply Subtype.ext
  have e : pullback.lift (f.1 ≫ P.srcT s ≫ P.identT s) f.1 (condW (tgt_identW (srcW f))) =
      f.1 ≫ pullback.lift (P.srcT s ≫ P.identT s) (𝟙 _) (by
        rw [Category.assoc, identT_tgtT, Category.comp_id, Category.id_comp]) := by
    rw [comp_pullbackLift]; congr 1
  change pullback.lift (f.1 ≫ P.srcT s ≫ P.identT s) f.1 _ ≫ P.compT s = f.1
  rw [e, Category.assoc, ident_compT, Category.comp_id]

lemma comp_identW (f : P.PtM s t) : compW f (identW (tgtW f)) (src_identW _).symm = f := by
  apply Subtype.ext
  have e : pullback.lift f.1 (f.1 ≫ P.tgtT s ≫ P.identT s) (condW (src_identW (tgtW f)).symm) =
      f.1 ≫ pullback.lift (𝟙 _) (P.tgtT s ≫ P.identT s) (by
        rw [Category.assoc, identT_srcT, Category.comp_id, Category.id_comp]) := by
    rw [comp_pullbackLift]; congr 1
  change pullback.lift f.1 (f.1 ≫ P.tgtT s ≫ P.identT s) _ ≫ P.compT s = f.1
  rw [e, Category.assoc, compT_ident, Category.comp_id]

lemma assocW (f g k : P.PtM s t) (h₁ : tgtW f = srcW g) (h₂ : tgtW g = srcW k) :
    compW (compW f g h₁) k ((tgt_compW f g h₁).trans h₂) =
      compW f (compW g k h₂) (h₁.trans (src_compW g k h₂).symm) := by
  apply Subtype.ext
  let p : W ⟶ pullback (pullback.snd (P.tgtT s) (P.srcT s) ≫ P.tgtT s) (P.srcT s) :=
    pullback.lift (pullback.lift f.1 g.1 (condW h₁)) k.1 (by
      rw [pullback.lift_snd_assoc]; exact condW h₂)
  have e1 : pullback.lift (pullback.lift f.1 g.1 (condW h₁) ≫ P.compT s) k.1
      (condW ((tgt_compW f g h₁).trans h₂)) = p ≫ pullback.lift _ _ (P.TT_h1 s) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have e2 : pullback.lift f.1 (pullback.lift g.1 k.1 (condW h₂) ≫ P.compT s)
      (condW (h₁.trans (src_compW g k h₂).symm)) = p ≫ pullback.lift _ _ (P.TT_h3 s) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          pullback.lift_snd]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  show pullback.lift (pullback.lift f.1 g.1 _ ≫ P.compT s) k.1 _ ≫ P.compT s =
    pullback.lift f.1 (pullback.lift g.1 k.1 _ ≫ P.compT s) _ ≫ P.compT s
  rw [e1, e2, Category.assoc, Category.assoc, compT_assoc]

section monoidal

/-- Pairs of objects over `t`, as a point of `O ×_B O`. -/
noncomputable abbrev ptPairO (a b : P.PtO s t) : W ⟶ pullback (P.pO s) (P.pO s) :=
  pullback.lift a.1 b.1 (a.2.trans b.2.symm)

/-- Pairs of arrows over `t`, as a point of `M ×_B M`. -/
noncomputable abbrev ptPairM (f g : P.PtM s t) : W ⟶ pullback (P.pM s) (P.pM s) :=
  pullback.lift f.1 g.1 (f.2.trans g.2.symm)

lemma src_tensorW (f g : P.PtM s t) : srcW (tensMorW f g) = tensObW (srcW f) (srcW g) := by
  apply Subtype.ext
  show (ptPairM f g ≫ P.tensM s) ≫ P.srcT s = ptPairO (srcW f) (srcW g) ≫ P.tensO s
  rw [Category.assoc, tensM_srcT, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

lemma tgt_tensorW (f g : P.PtM s t) : tgtW (tensMorW f g) = tensObW (tgtW f) (tgtW g) := by
  apply Subtype.ext
  show (ptPairM f g ≫ P.tensM s) ≫ P.tgtT s = ptPairO (tgtW f) (tgtW g) ≫ P.tensO s
  rw [Category.assoc, tensM_tgtT, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

lemma tensor_identW (a b : P.PtO s t) : tensMorW (identW a) (identW b) = identW (tensObW a b) := by
  apply Subtype.ext
  show ptPairM (identW a) (identW b) ≫ P.tensM s = (ptPairO a b ≫ P.tensO s) ≫ P.identT s
  have e : ptPairM (identW a) (identW b) = ptPairO a b ≫ pullback.lift _ _ (P.OO_ident_cond s) := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, tensM_ident, Category.assoc]

lemma tensor_compW (f f' g g' : P.PtM s t) (h : tgtW f = srcW f') (h' : tgtW g = srcW g') :
    tensMorW (compW f f' h) (compW g g' h') =
      compW (tensMorW f g) (tensMorW f' g') (by rw [tgt_tensorW, src_tensorW, h, h']) := by
  apply Subtype.ext
  let p : W ⟶ P.DC s := pullback.lift (pullback.lift f.1 f'.1 (condW h)) (pullback.lift g.1 g'.1 (condW h'))
    (by simp only [pC, pullback.lift_fst_assoc]; exact f.2.trans g.2.symm)
  have e1 : ptPairM (compW f f' h) (compW g g' h') = p ≫ pullback.lift _ _ (P.IL_cond s) := by
    apply pullback.hom_ext <;> simp [p]
  have e2 : pullback.lift (ptPairM f g ≫ P.tensM s) (ptPairM f' g' ≫ P.tensM s)
      (condW (by rw [tgt_tensorW, src_tensorW, h, h'] : tgtW (tensMorW f g) = srcW (tensMorW f' g'))) =
      p ≫ pullback.lift _ _ (P.IR_cond s) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [p]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [p]
  show ptPairM (compW f f' h) (compW g g' h') ≫ P.tensM s =
    pullback.lift (ptPairM f g ≫ P.tensM s) (ptPairM f' g' ≫ P.tensM s) _ ≫ P.compT s
  rw [e1, e2, Category.assoc, Category.assoc, tensM_compT]

lemma tensorOb_assocW (a b c : P.PtO s t) :
    tensObW (tensObW a b) c = tensObW a (tensObW b c) := by
  apply Subtype.ext
  let p : W ⟶ P.TQ s := pullback.lift (ptPairO a b) c.1 (by rw [pullback.lift_fst_assoc, a.2, c.2])
  have e1 : ptPairO (tensObW a b) c = p ≫ pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h1 s) := by
    apply pullback.hom_ext <;> simp [p]
  have e2 : ptPairO a (tensObW b c) = p ≫ pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h3 s) := by
    apply pullback.hom_ext
    · simp [p]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      show ptPairO b c ≫ P.tensO s = _
      congr 1
      apply pullback.hom_ext <;> simp [p]
  show ptPairO (tensObW a b) c ≫ P.tensO s = ptPairO a (tensObW b c) ≫ P.tensO s
  rw [e1, e2, Category.assoc, Category.assoc, tensO_assoc]

lemma tensorMor_assocW (f g k : P.PtM s t) :
    tensMorW (tensMorW f g) k = tensMorW f (tensMorW g k) := by
  apply Subtype.ext
  let p : W ⟶ P.TQM s := pullback.lift (ptPairM f g) k.1 (by rw [pullback.lift_fst_assoc, f.2, k.2])
  have e1 : ptPairM (tensMorW f g) k = p ≫ pullback.lift (f := P.pM s) (g := P.pM s) _ _ (P.TQM_h1 s) := by
    apply pullback.hom_ext <;> simp [p]
  have e2 : ptPairM f (tensMorW g k) = p ≫ pullback.lift (f := P.pM s) (g := P.pM s) _ _ (P.TQM_h3 s) := by
    apply pullback.hom_ext
    · simp [p]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      show ptPairM g k ≫ P.tensM s = _
      congr 1
      apply pullback.hom_ext <;> simp [p]
  show ptPairM (tensMorW f g) k ≫ P.tensM s = ptPairM f (tensMorW g k) ≫ P.tensM s
  rw [e1, e2, Category.assoc, Category.assoc, tensM_assoc]

lemma unit_tensorObW (a : P.PtO s t) : tensObW (unitW P s t) a = a := by
  apply Subtype.ext
  have e : ptPairO (unitW P s t) a = a.1 ≫ pullback.lift (P.pO s ≫ P.unitT s) (𝟙 _) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) := by
    have ha : ∀ {Z : Scheme.{0}} (k : B ⟶ Z), a.1 ≫ P.pO s ≫ k = t ≫ k :=
      fun k => by rw [← Category.assoc, a.2]
    apply pullback.hom_ext <;> simp [ha]
  show ptPairO (unitW P s t) a ≫ P.tensO s = a.1
  rw [e, Category.assoc, unitT_tensO, Category.comp_id]

lemma tensorOb_unitW (a : P.PtO s t) : tensObW a (unitW P s t) = a := by
  apply Subtype.ext
  have e : ptPairO a (unitW P s t) = a.1 ≫ pullback.lift (𝟙 _) (P.pO s ≫ P.unitT s) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) := by
    have ha : ∀ {Z : Scheme.{0}} (k : B ⟶ Z), a.1 ≫ P.pO s ≫ k = t ≫ k :=
      fun k => by rw [← Category.assoc, a.2]
    apply pullback.hom_ext <;> simp [ha]
  show ptPairO a (unitW P s t) ≫ P.tensO s = a.1
  rw [e, Category.assoc, tensO_unitT, Category.comp_id]

lemma unit_tensorMorW (f : P.PtM s t) : tensMorW (identW (unitW P s t)) f = f := by
  apply Subtype.ext
  have e : ptPairM (identW (unitW P s t)) f = f.1 ≫ pullback.lift _ _ (P.unitM_cond s) := by
    have hf : ∀ {Z : Scheme.{0}} (k : B ⟶ Z), f.1 ≫ P.pM s ≫ k = t ≫ k :=
      fun k => by rw [← Category.assoc, f.2]
    apply pullback.hom_ext <;> simp [hf]
  show ptPairM (identW (unitW P s t)) f ≫ P.tensM s = f.1
  rw [e, Category.assoc, unit_tensM, Category.comp_id]

lemma tensorMor_unitW (f : P.PtM s t) : tensMorW f (identW (unitW P s t)) = f := by
  apply Subtype.ext
  have e : ptPairM f (identW (unitW P s t)) = f.1 ≫ pullback.lift _ _ (P.unitM_cond' s) := by
    have hf : ∀ {Z : Scheme.{0}} (k : B ⟶ Z), f.1 ≫ P.pM s ≫ k = t ≫ k :=
      fun k => by rw [← Category.assoc, f.2]
    apply pullback.hom_ext <;> simp [hf]
  show ptPairM f (identW (unitW P s t)) ≫ P.tensM s = f.1
  rw [e, Category.assoc, tensM_unit, Category.comp_id]

end monoidal

section symmetry

lemma src_symW (a b : P.PtO s t) : srcW (symW a b) = tensObW a b := by
  apply Subtype.ext
  show (ptPairO a b ≫ P.symT s) ≫ P.srcT s = ptPairO a b ≫ P.tensO s
  rw [Category.assoc, symT_srcT]

lemma tgt_symW (a b : P.PtO s t) : tgtW (symW a b) = tensObW b a := by
  apply Subtype.ext
  show (ptPairO a b ≫ P.symT s) ≫ P.tgtT s = ptPairO b a ≫ P.tensO s
  rw [Category.assoc, symT_tgtT, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp [braidOO]

lemma sym_naturalW (f g : P.PtM s t) :
    compW (tensMorW f g) (symW (tgtW f) (tgtW g)) (by rw [tgt_tensorW, src_symW]) =
      compW (symW (srcW f) (srcW g)) (tensMorW g f) (by rw [tgt_symW, src_tensorW]) := by
  apply Subtype.ext
  have e1 : pullback.lift (ptPairM f g ≫ P.tensM s) (ptPairO (tgtW f) (tgtW g) ≫ P.symT s)
      (condW (by rw [tgt_tensorW, src_symW] : tgtW (tensMorW f g) = srcW (symW (tgtW f) (tgtW g)))) =
      ptPairM f g ≫ pullback.lift _ _ (P.nat_h1 s) := by
    apply pullback.hom_ext
    · simp
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp
  have e2 : pullback.lift (ptPairO (srcW f) (srcW g) ≫ P.symT s) (ptPairM g f ≫ P.tensM s)
      (condW (by rw [tgt_symW, src_tensorW] : tgtW (symW (srcW f) (srcW g)) = srcW (tensMorW g f))) =
      ptPairM f g ≫ pullback.lift _ _ (P.nat_h2 s) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [braidMM]
  show pullback.lift (ptPairM f g ≫ P.tensM s) (ptPairO (tgtW f) (tgtW g) ≫ P.symT s) _ ≫ P.compT s =
    pullback.lift (ptPairO (srcW f) (srcW g) ≫ P.symT s) (ptPairM g f ≫ P.tensM s) _ ≫ P.compT s
  rw [e1, e2, Category.assoc, Category.assoc, symT_natural]

lemma sym_unit_leftW (a : P.PtO s t) : symW (unitW P s t) a = identW a := by
  apply Subtype.ext
  have e : ptPairO (unitW P s t) a = a.1 ≫ pullback.lift (P.pO s ≫ P.unitT s) (𝟙 _) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) := by
    have ha : ∀ {Z : Scheme.{0}} (k : B ⟶ Z), a.1 ≫ P.pO s ≫ k = t ≫ k :=
      fun k => by rw [← Category.assoc, a.2]
    apply pullback.hom_ext <;> simp [ha]
  show ptPairO (unitW P s t) a ≫ P.symT s = a.1 ≫ P.identT s
  rw [e, Category.assoc, unit_symT]

lemma sym_unit_rightW (a : P.PtO s t) : symW a (unitW P s t) = identW a := by
  apply Subtype.ext
  have e : ptPairO a (unitW P s t) = a.1 ≫ pullback.lift (𝟙 _) (P.pO s ≫ P.unitT s) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) := by
    have ha : ∀ {Z : Scheme.{0}} (k : B ⟶ Z), a.1 ≫ P.pO s ≫ k = t ≫ k :=
      fun k => by rw [← Category.assoc, a.2]
    apply pullback.hom_ext <;> simp [ha]
  show ptPairO a (unitW P s t) ≫ P.symT s = a.1 ≫ P.identT s
  rw [e, Category.assoc, symT_unit]

lemma sym_symW (a b : P.PtO s t) :
    compW (symW a b) (symW b a) (by rw [tgt_symW, src_symW]) = identW (tensObW a b) := by
  apply Subtype.ext
  have e : pullback.lift (ptPairO a b ≫ P.symT s) (ptPairO b a ≫ P.symT s)
      (condW (by rw [tgt_symW, src_symW] : tgtW (symW a b) = srcW (symW b a))) =
      ptPairO a b ≫ pullback.lift _ _ (P.symsym_cond s) := by
    apply pullback.hom_ext
    · simp
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [braidOO]
  show pullback.lift (ptPairO a b ≫ P.symT s) (ptPairO b a ≫ P.symT s) _ ≫ P.compT s =
    (ptPairO a b ≫ P.tensO s) ≫ P.identT s
  rw [e, Category.assoc, symT_symT, Category.assoc]

lemma hexagonW (a b c : P.PtO s t) :
    symW (tensObW a b) c =
      compW (tensMorW (identW a) (symW b c)) (tensMorW (symW a c) (identW b))
        (by rw [tgt_tensorW, src_tensorW, tgt_identW, tgt_symW, src_symW, src_identW,
          tensorOb_assocW]) := by
  apply Subtype.ext
  let p : W ⟶ P.TQ s := pullback.lift (ptPairO a b) c.1 (by rw [pullback.lift_fst_assoc, a.2, c.2])
  have e1 : ptPairO (tensObW a b) c = p ≫ pullback.lift _ _ (P.TQ_h1 s) := by
    apply pullback.hom_ext <;> simp [p]
  have hA1 : ptPairM (identW a) (symW b c) = p ≫ pullback.lift _ _ (P.A1cond s) := by
    apply pullback.hom_ext
    · simp [p]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      show ptPairO b c ≫ P.symT s = _
      congr 1
      apply pullback.hom_ext <;> simp [p]
  have hA2 : ptPairM (symW a c) (identW b) = p ≫ pullback.lift _ _ (P.A2cond s) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc]
      show ptPairO a c ≫ P.symT s = _
      congr 1
      apply pullback.hom_ext <;> simp [p]
    · simp [p]
  have e2 : pullback.lift (ptPairM (identW a) (symW b c) ≫ P.tensM s) (ptPairM (symW a c) (identW b) ≫ P.tensM s)
      (condW (by rw [tgt_tensorW, src_tensorW, tgt_identW, tgt_symW, src_symW, src_identW,
          tensorOb_assocW] :
        tgtW (tensMorW (identW a) (symW b c)) = srcW (tensMorW (symW a c) (identW b)))) =
      p ≫ pullback.lift _ _ (P.A_cond s) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, hA1, A1, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hA2, A2, Category.assoc]
  show ptPairO (tensObW a b) c ≫ P.symT s =
    pullback.lift (ptPairM (identW a) (symW b c) ≫ P.tensM s) (ptPairM (symW a c) (identW b) ≫ P.tensM s) _ ≫
      P.compT s
  rw [e1, e2, Category.assoc, Category.assoc, symT_hexagon]

end symmetry

variable (P s t) in
/-- The strict symmetric monoidal category of points over `t : W ⟶ B` of the all-rank internal
action category. -/
noncomputable def pointCatW : StrictPermCat.{0} where
  Ob := P.PtO s t
  Mor := P.PtM s t
  src := srcW
  tgt := tgtW
  ident := identW
  comp := compW
  src_ident := src_identW
  tgt_ident := tgt_identW
  src_comp := src_compW
  tgt_comp := tgt_compW
  ident_comp := ident_compW
  comp_ident := comp_identW
  assoc := assocW
  unit := unitW P s t
  tensorOb := tensObW
  tensorMor := tensMorW
  src_tensor := src_tensorW
  tgt_tensor := tgt_tensorW
  tensor_ident := tensor_identW
  tensor_comp := tensor_compW
  tensorOb_assoc := tensorOb_assocW
  tensorMor_assoc := tensorMor_assocW
  unit_tensorOb := unit_tensorObW
  tensorOb_unit := tensorOb_unitW
  unit_tensorMor := unit_tensorMorW
  tensorMor_unit := tensorMor_unitW
  sym := symW
  src_sym := src_symW
  tgt_sym := tgt_symW
  sym_natural := sym_naturalW
  sym_unit_left := sym_unit_leftW
  sym_unit_right := sym_unit_rightW
  sym_sym := sym_symW
  hexagon := hexagonW

section groupoid

/-- The inverse of a point arrow. -/
noncomputable abbrev invW (f : P.PtM s t) : P.PtM s t :=
  ⟨f.1 ≫ P.invT s, by rw [Category.assoc, invT_pM, f.2]⟩

/-- Every arrow of the category of points is invertible. -/
theorem isIso_pointW (f : P.PtM s t) : (P.pointCatW s t).IsIsoMor f := by
  refine ⟨invW f, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    show f.1 ≫ P.tgtT s = (f.1 ≫ P.invT s) ≫ P.srcT s
    rw [Category.assoc, invT_srcT]
  · apply Subtype.ext
    show (f.1 ≫ P.invT s) ≫ P.tgtT s = f.1 ≫ P.srcT s
    rw [Category.assoc, invT_tgtT]
  · apply Subtype.ext
    show pullback.lift f.1 (f.1 ≫ P.invT s) _ ≫ P.compT s = (f.1 ≫ P.srcT s) ≫ P.identT s
    have e : pullback.lift f.1 (f.1 ≫ P.invT s) (by rw [Category.assoc, invT_srcT]) =
        f.1 ≫ pullback.lift _ _ (P.comp_inv_cond s) := by
      apply pullback.hom_ext <;> simp
    rw [e, Category.assoc, compT_invT, Category.assoc]
  · apply Subtype.ext
    show pullback.lift (f.1 ≫ P.invT s) f.1 _ ≫ P.compT s = ((f.1 ≫ P.invT s) ≫ P.srcT s) ≫ P.identT s
    have e : pullback.lift (f.1 ≫ P.invT s) f.1 (by rw [Category.assoc, invT_tgtT]) =
        f.1 ≫ pullback.lift _ _ (P.inv_comp_cond s) := by
      apply pullback.hom_ext <;> simp
    rw [e, Category.assoc, invT_compT, Category.assoc, Category.assoc,
      show P.invT s ≫ P.srcT s ≫ P.identT s = P.tgtT s ≫ P.identT s by
        rw [← Category.assoc, invT_srcT]]

end groupoid

section baseChange

variable {W' : Scheme.{0}} (u : W' ⟶ W) {t' : W' ⟶ B} (ht : u ≫ t = t')

variable (P s t) in
/-- Base change of points along a map of test schemes, as a strict functor. -/
noncomputable def baseChangeW : StrictPermFunctor (P.pointCatW s t) (P.pointCatW s t') where
  obj x := ⟨u ≫ x.1, by rw [Category.assoc, x.2, ht]⟩
  map f := ⟨u ≫ f.1, by rw [Category.assoc, f.2, ht]⟩
  map_src f := Subtype.ext (Category.assoc _ _ _)
  map_tgt f := Subtype.ext (Category.assoc _ _ _)
  map_ident a := Subtype.ext (Category.assoc _ _ _).symm
  map_comp f g h := by
    apply Subtype.ext
    show u ≫ pullback.lift f.1 g.1 _ ≫ P.compT s = pullback.lift (u ≫ f.1) (u ≫ g.1) _ ≫ P.compT s
    rw [← Category.assoc, comp_pullbackLift]
  obj_unit := Subtype.ext (by
    show u ≫ t ≫ P.unitT s = t' ≫ P.unitT s
    rw [← Category.assoc, ht])
  obj_tensor a b := by
    apply Subtype.ext
    show u ≫ pullback.lift a.1 b.1 _ ≫ P.tensO s = pullback.lift (u ≫ a.1) (u ≫ b.1) _ ≫ P.tensO s
    rw [← Category.assoc, comp_pullbackLift]
  map_tensor f g := by
    apply Subtype.ext
    show u ≫ pullback.lift f.1 g.1 _ ≫ P.tensM s = pullback.lift (u ≫ f.1) (u ≫ g.1) _ ≫ P.tensM s
    rw [← Category.assoc, comp_pullbackLift]
  map_sym a b := by
    apply Subtype.ext
    show u ≫ pullback.lift a.1 b.1 _ ≫ P.symT s = pullback.lift (u ≫ a.1) (u ≫ b.1) _ ≫ P.symT s
    rw [← Category.assoc, comp_pullbackLift]

@[simp] lemma baseChangeW_obj (x : P.PtO s t) : ((P.baseChangeW s t u ht).obj x).1 = u ≫ x.1 := rfl

@[simp] lemma baseChangeW_map (f : P.PtM s t) : ((P.baseChangeW s t u ht).map f).1 = u ≫ f.1 := rfl

end baseChange

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
