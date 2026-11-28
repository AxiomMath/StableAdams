module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Lemma
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Colimits of simplicial sets are stable under pullback

For a colimit cocone `c` of `F : J ⥤ sSet`, a map `g : colim F → S` and `p : E → S`, the cocone
`E ×_S F(j) → E ×_S colim F` is again a colimit. Degreewise this is the fiberwise calculation of a colimit
of sets: a simplex `(e, t)` of `E ×_S colim F` has `t = c_j(x)` for some `j`, and two representatives
`(e, x)`, `(e, x')` with the same `e` are identified by the zigzag identifying `x` and `x'`, carried along
with the constant first coordinate `e`.
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification.Univ

universe u v

namespace SxBaseU

open SSet

variable {S E : SSet.{u}} (p : E ⟶ S)

/-! ### Simplices of pullbacks -/

section Elt

variable {X : SSet.{u}} (g : X ⟶ S)

/-- The simplex `(e, x)` of `E ×_S X`. -/
noncomputable def pbMk {n : ℕ} (e : E _⦋n⦌) (x : X _⦋n⦌) (h : p.app _ e = g.app _ x) : (pullback p g) _⦋n⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm e) (yonedaEquiv.symm x)
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]))

lemma fst_pbMk {n : ℕ} (e : E _⦋n⦌) (x : X _⦋n⦌) (h) : (pullback.fst p g).app _ (pbMk p g e x h) = e := by
  unfold pbMk
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

lemma snd_pbMk {n : ℕ} (e : E _⦋n⦌) (x : X _⦋n⦌) (h) : (pullback.snd p g).app _ (pbMk p g e x h) = x := by
  unfold pbMk
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

lemma pb_ext {n : ℕ} {s s' : (pullback p g) _⦋n⦌} (h₁ : (pullback.fst p g).app _ s = (pullback.fst p g).app _ s')
    (h₂ : (pullback.snd p g).app _ s = (pullback.snd p g).app _ s') : s = s' := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

lemma pb_cond {n : ℕ} (s : (pullback p g) _⦋n⦌) :
    p.app _ ((pullback.fst p g).app _ s) = g.app _ ((pullback.snd p g).app _ s) :=
  congrArg (fun φ => φ.app _ s) (pullback.condition (f := p) (g := g))

lemma eq_pbMk {n : ℕ} (s : (pullback p g) _⦋n⦌) :
    s = pbMk p g ((pullback.fst p g).app _ s) ((pullback.snd p g).app _ s) (pb_cond p g s) :=
  pb_ext p g (fst_pbMk p g _ _ _).symm (snd_pbMk p g _ _ _).symm

end Elt

/-! ### The pulled-back cocone -/

section Cocone

variable {J : Type v} [SmallCategory J] {F : J ⥤ SSet.{u}} (c : Cocone F) (g : c.pt ⟶ S)

/-- The pulled-back diagram `j ↦ E ×_S F(j)`. -/
noncomputable abbrev PF : J ⥤ SSet.{u} where
  obj j := pullback p (c.ι.app j ≫ g)
  map φ := pullback.map _ _ _ _ (𝟙 E) (F.map φ) (𝟙 S) (by simp) (by rw [Category.comp_id, ← Category.assoc, c.w])
  map_id j := by
    apply pullback.hom_ext
    · simp only [pullback.map, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · simp only [pullback.map, pullback.lift_snd, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp φ ψ := by
    apply pullback.hom_ext
    · simp only [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, Category.comp_id]
    · simp only [pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        CategoryTheory.Functor.map_comp]

lemma PF_map_fst {j j' : J} (φ : j ⟶ j') : (PF p c g).map φ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp only [PF, pullback.map, pullback.lift_fst, Category.comp_id]

lemma PF_map_snd {j j' : J} (φ : j ⟶ j') :
    (PF p c g).map φ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ F.map φ := by
  simp only [PF, pullback.map, pullback.lift_snd]

/-- The comparison `E ×_S F(j) → E ×_S colim F`. -/
noncomputable def PCι (j : J) : pullback p (c.ι.app j ≫ g) ⟶ pullback p g :=
  pullback.map _ _ _ _ (𝟙 E) (c.ι.app j) (𝟙 S) (by simp) (by simp)

lemma PCι_fst (j : J) : PCι p c g j ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp only [PCι, pullback.map, pullback.lift_fst, Category.comp_id]

lemma PCι_snd (j : J) : PCι p c g j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c.ι.app j := by
  simp only [PCι, pullback.map, pullback.lift_snd]

/-- The pulled-back cocone `E ×_S F(j) → E ×_S colim F`. -/
noncomputable abbrev PC : Cocone (PF p c g) where
  pt := pullback p g
  ι :=
    { app j := PCι p c g j
      naturality j j' φ := by
        refine Eq.trans ?_ (Category.comp_id (PCι p c g j)).symm
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans ((congrArg _ (PCι_fst p c g j')).trans
            ((PF_map_fst p c g φ).trans (PCι_fst p c g j).symm))
        · refine (Category.assoc _ _ _).trans ((congrArg _ (PCι_snd p c g j')).trans ?_)
          refine (Category.assoc _ _ _).symm.trans ?_
          rw [PF_map_snd, Category.assoc, c.w, PCι_snd] }

lemma PC_fst (j : J) : (PC p c g).ι.app j ≫ pullback.fst _ _ = pullback.fst _ _ := PCι_fst p c g j

lemma PC_snd (j : J) : (PC p c g).ι.app j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c.ι.app j := PCι_snd p c g j

variable {c}

/-- Cocone values are constant along the identifying zigzags. -/
lemma val_eqvGen {n : ℕ} {a b : Σ j, (F.obj j) _⦋n⦌}
    (h : Relation.EqvGen (F ⋙ (evaluation _ _).obj (op ⦋n⦌)).ColimitTypeRel a b) :
    (c.ι.app a.1).app _ a.2 = (c.ι.app b.1).app _ b.2 := by
  induction h with
  | rel a b r =>
    obtain ⟨φ, hφ⟩ := r
    change _ = (c.ι.app b.1).app _ b.2
    rw [hφ]
    change _ = (F.map φ ≫ c.ι.app b.1).app _ a.2
    rw [c.w]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The zigzags lift with a constant first coordinate.** -/
lemma lift_eqvGen {n : ℕ} (e : E _⦋n⦌) {a b : Σ j, (F.obj j) _⦋n⦌}
    (h : Relation.EqvGen (F ⋙ (evaluation _ _).obj (op ⦋n⦌)).ColimitTypeRel a b)
    (ha : p.app _ e = (c.ι.app a.1 ≫ g).app _ a.2) (hb : p.app _ e = (c.ι.app b.1 ≫ g).app _ b.2) :
    (PF p c g ⋙ (evaluation _ _).obj (op ⦋n⦌)).ιColimitType a.1 (pbMk p _ e a.2 ha) =
      (PF p c g ⋙ (evaluation _ _).obj (op ⦋n⦌)).ιColimitType b.1 (pbMk p _ e b.2 hb) := by
  induction h with
  | rel a b r =>
    obtain ⟨φ, hφ⟩ := r
    have e1 : pbMk p _ e b.2 hb = ((PF p c g).map φ).app _ (pbMk p _ e a.2 ha) := by
      apply pb_ext
      · rw [fst_pbMk]
        exact ((congrArg (fun ψ => ψ.app _ (pbMk p _ e a.2 ha)) (PF_map_fst p c g φ)).trans (fst_pbMk p _ _ _ _)).symm
      · rw [snd_pbMk]
        exact hφ.trans ((congrArg (fun z => (F.map φ).app _ z) (snd_pbMk p _ e a.2 ha)).symm.trans
          (congrArg (fun ψ => ψ.app _ (pbMk p _ e a.2 ha)) (PF_map_snd p c g φ)).symm)
    rw [e1]
    exact (Functor.ιColimitType_map (PF p c g ⋙ (evaluation _ _).obj (op ⦋n⦌)) φ _).symm
  | refl => rfl
  | symm a b h' ih => exact (ih hb ha).symm
  | trans a b d h₁ h₂ ih₁ ih₂ =>
    have hm : p.app _ e = (c.ι.app b.1 ≫ g).app _ b.2 := by
      rw [ha]
      change g.app _ ((c.ι.app a.1).app _ a.2) = g.app _ ((c.ι.app b.1).app _ b.2)
      rw [val_eqvGen h₁]
    exact (ih₁ ha hm).trans (ih₂ hm hb)

lemma PC_app_fst (j : J) {n : ℕ} (q : (pullback p (c.ι.app j ≫ g)) _⦋n⦌) :
    (pullback.fst p g).app _ ((PCι p c g j).app _ q) = (pullback.fst p (c.ι.app j ≫ g)).app _ q :=
  congrArg (fun φ => φ.app _ q) (PCι_fst p c g j)

lemma PC_app_snd (j : J) {n : ℕ} (q : (pullback p (c.ι.app j ≫ g)) _⦋n⦌) :
    (pullback.snd p g).app _ ((PCι p c g j).app _ q) = (c.ι.app j).app _ ((pullback.snd p (c.ι.app j ≫ g)).app _ q) :=
  congrArg (fun φ => φ.app _ q) (PCι_snd p c g j)

variable (hc : IsColimit c)

include hc in
/-- **Pullback preserves colimits of simplicial sets.** -/
noncomputable def PC_isColimit : IsColimit (PC p c g) := by
  apply evaluationJointlyReflectsColimits
  rintro ⟨⟨n⟩⟩
  have hcn := (Types.isColimit_iff_coconeTypesIsColimit _).1 ⟨isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) hc⟩
  refine ((Types.isColimit_iff_coconeTypesIsColimit _).2 ⟨⟨?_, ?_⟩⟩).some
  · intro u v huv
    induction u using Quot.ind with | mk a => ?_
    induction v using Quot.ind with | mk b => ?_
    obtain ⟨j, q⟩ := a
    obtain ⟨j', q'⟩ := b
    let q₁ : (pullback p (c.ι.app j ≫ g)) _⦋n⦌ := q
    let q₂ : (pullback p (c.ι.app j' ≫ g)) _⦋n⦌ := q'
    have huv' : (PCι p c g j).app _ q₁ = (PCι p c g j').app _ q₂ := huv
    have h1 : (pullback.fst p (c.ι.app j ≫ g)).app _ q₁ = (pullback.fst p (c.ι.app j' ≫ g)).app _ q₂ :=
      (PC_app_fst p g j q₁).symm.trans ((congrArg _ huv').trans (PC_app_fst p g j' q₂))
    have h2 : (c.ι.app j).app _ ((pullback.snd p (c.ι.app j ≫ g)).app _ q₁) = (c.ι.app j').app _ ((pullback.snd p (c.ι.app j' ≫ g)).app _ q₂) :=
      (PC_app_snd p g j q₁).symm.trans ((congrArg _ huv').trans (PC_app_snd p g j' q₂))
    have hz : (F ⋙ (evaluation _ _).obj (op ⦋n⦌)).ιColimitType j ((pullback.snd p (c.ι.app j ≫ g)).app _ q₁) =
        (F ⋙ (evaluation _ _).obj (op ⦋n⦌)).ιColimitType j' ((pullback.snd p (c.ι.app j' ≫ g)).app _ q₂) :=
      hcn.bijective.1 h2
    rw [Functor.ιColimitType_eq_iff] at hz
    have key := lift_eqvGen p g ((pullback.fst p (c.ι.app j ≫ g)).app _ q₁) hz (pb_cond p _ q₁)
      ((congrArg (p.app _) h1).trans (pb_cond p _ q₂))
    have e1 : pbMk p _ ((pullback.fst p (c.ι.app j ≫ g)).app _ q₁) ((pullback.snd p (c.ι.app j ≫ g)).app _ q₁) (pb_cond p _ q₁) = q₁ :=
      (eq_pbMk p _ q₁).symm
    have e2 : pbMk p _ ((pullback.fst p (c.ι.app j ≫ g)).app _ q₁) ((pullback.snd p (c.ι.app j' ≫ g)).app _ q₂)
        ((congrArg (p.app _) h1).trans (pb_cond p _ q₂)) = q₂ :=
      pb_ext p _ ((fst_pbMk p _ _ _ _).trans h1) (snd_pbMk p _ _ _ _)
    simp only at key
    rw [e1, e2] at key
    exact key
  · intro s
    let s' : (pullback p g) _⦋n⦌ := s
    obtain ⟨j, x, hx⟩ := hcn.ι_jointly_surjective ((pullback.snd p g).app _ s')
    have hx' : (c.ι.app j).app _ x = (pullback.snd p g).app _ s' := hx
    have h : p.app _ ((pullback.fst p g).app _ s') = (c.ι.app j ≫ g).app _ x := by
      rw [pb_cond, ← hx']
      rfl
    refine ⟨Quot.mk _ ⟨j, pbMk p _ _ x h⟩, ?_⟩
    change (PCι p c g j).app _ (pbMk p _ _ x h) = s'
    apply pb_ext
    · rw [PC_app_fst, fst_pbMk]
    · rw [PC_app_snd, snd_pbMk]
      exact hx'

end Cocone

end SxBaseU

end StableAdams.SectionedFibrationClassification.Univ
