module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Equivariant.PushoutPullback
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.OneDegreeExtension
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.EquivariantLatchingMatching
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.Lifting
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.Stage
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The relative arrows of the assembled factorization

For the assembled factorization `A → Z → B` and every rank `n ≥ 1`, `λ_n(A → Z)` is isomorphic
(as an arrow of `Σₙ`-objects) to the chosen group factor `ι` at stage `n`, and `μ_n(Z → B)` to the
chosen `π` ("their relative arrows are exactly the two chosen factors"). Hence the BF classes of
both maps are those of the group factors (`lam_iso`, `mu_iso`).

The comparison goes through the extension data: `λ_n` only depends on the extension data of
`Z|_{≤ n}` (`relLAct`), which is invariant under isomorphisms of extension data, and the
restriction of `Z` to `𝓕_{≤ n}` is the `n`-th stage, whose extension data is the glued
`(T, Z_n, inr ≫ ι, π ≫ snd)`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u v w

namespace StableAdams.SectionedFibrationClassification.BFGamma

open OneDeg

section Rel

variable {n : ℕ} {A B : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}} {d d' : ExtData.{u} n}

lemma relL_w (m : (extRes.{u} n).obj ((resLT (n + 1)).obj A) ⟶ d) :
    latchMap n A ≫ m.z = tLatchMap m.φ ≫ d.a :=
  (congrArg (· ≫ m.z) (extRes_res_a' n A)).symm.trans m.wa

/-- The relative latching map computed from extension data. -/
noncomputable def relLAct (m : (extRes.{u} n).obj ((resLT (n + 1)).obj A) ⟶ d) :
    actPushout (latchMap n A) (tLatchMap m.φ) ⟶ d.Z :=
  aDesc _ _ m.z d.a (relL_w m)

lemma relM_w (m : d ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj B)) :
    m.z ≫ matchMap n B = d.b ≫ tMatchMap m.φ :=
  (congrArg (m.z ≫ ·) (extRes_res_b' n B)).symm.trans m.wb

/-- The relative matching map computed from extension data. -/
noncomputable def relMAct (m : d ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj B)) :
    d.Z ⟶ actPullback (matchMap n B) (tMatchMap m.φ) :=
  aLift _ _ m.z d.b (relM_w m)

/-- `λ_n(α)` is the relative latching map of the extension data of `α|_{≤ n}`. -/
noncomputable def lamIso {W : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}} (α : A ⟶ W) :
    CategoryTheory.Arrow.mk (lamAct n α) ≅
      CategoryTheory.Arrow.mk (relLAct ((extRes.{u} n).map ((resLT (n + 1)).map α))) :=
  CategoryTheory.Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
    apply Action.Hom.ext
    change 𝟙 _ ≫ pushout.desc _ _ _ = relLatch n α ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply pushout.hom_ext
    · exact (pushout.inl_desc _ _ _).trans (inl_relLatch n α).symm
    · exact (pushout.inr_desc _ _ _).trans ((extRes_res_a n W).trans (inr_relLatch n α).symm))

/-- `μ_n(β)` is the relative matching map of the extension data of `β|_{≤ n}`. -/
noncomputable def muIso {W : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}} (β : W ⟶ B) :
    CategoryTheory.Arrow.mk (muAct n β) ≅
      CategoryTheory.Arrow.mk (relMAct ((extRes.{u} n).map ((resLT (n + 1)).map β))) :=
  CategoryTheory.Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
    apply Action.Hom.ext
    change 𝟙 _ ≫ pullback.lift _ _ _ = relMatch n β ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (relMatch_fst n β).symm
    · exact (pullback.lift_snd _ _ _).trans ((extRes_res_b n W).trans (relMatch_snd n β).symm))

lemma tLatchMap_iso (e : d ≅ d') : tLatchMap e.hom.φ ≫ tLatchMap e.inv.φ = 𝟙 _ := by
  rw [← tLatchMap_comp, ← ExtData.comp_φ, e.hom_inv_id, ExtData.id_φ, tLatchMap_id]

lemma tLatchMap_iso' (e : d ≅ d') : tLatchMap e.inv.φ ≫ tLatchMap e.hom.φ = 𝟙 _ := by
  rw [← tLatchMap_comp, ← ExtData.comp_φ, e.inv_hom_id, ExtData.id_φ, tLatchMap_id]

lemma tMatchMap_iso (e : d ≅ d') : tMatchMap e.hom.φ ≫ tMatchMap e.inv.φ = 𝟙 _ := by
  rw [← tMatchMap_comp, ← ExtData.comp_φ, e.hom_inv_id, ExtData.id_φ, tMatchMap_id]

lemma tMatchMap_iso' (e : d ≅ d') : tMatchMap e.inv.φ ≫ tMatchMap e.hom.φ = 𝟙 _ := by
  rw [← tMatchMap_comp, ← ExtData.comp_φ, e.inv_hom_id, ExtData.id_φ, tMatchMap_id]

lemma relLAct_inl (m : (extRes.{u} n).obj ((resLT (n + 1)).obj A) ⟶ d) :
    aInl _ _ ≫ relLAct m = m.z := aInl_desc _ _ _ _ (relL_w m)

lemma relLAct_inr (m : (extRes.{u} n).obj ((resLT (n + 1)).obj A) ⟶ d) :
    aInr _ _ ≫ relLAct m = d.a := aInr_desc _ _ _ _ (relL_w m)

section PO

variable (m₁ : (extRes.{u} n).obj ((resLT (n + 1)).obj A) ⟶ d)
  (m₂ : (extRes.{u} n).obj ((resLT (n + 1)).obj A) ⟶ d') (e : d ≅ d')
  (h' : tLatchMap m₁.φ ≫ tLatchMap e.hom.φ = tLatchMap m₂.φ)
  (h'' : tLatchMap m₂.φ ≫ tLatchMap e.inv.φ = tLatchMap m₁.φ)

include h' in
lemma poHom_w : latchMap n A ≫ aInl (latchMap n A) (tLatchMap m₂.φ) =
    tLatchMap m₁.φ ≫ tLatchMap e.hom.φ ≫ aInr (latchMap n A) (tLatchMap m₂.φ) :=
  (aInl_comm (latchMap n A) (tLatchMap m₂.φ)).trans ((congrArg
    (· ≫ aInr (latchMap n A) (tLatchMap m₂.φ)) h'.symm).trans (Category.assoc _ _ _))

include h'' in
lemma poInv_w : latchMap n A ≫ aInl (latchMap n A) (tLatchMap m₁.φ) =
    tLatchMap m₂.φ ≫ tLatchMap e.inv.φ ≫ aInr (latchMap n A) (tLatchMap m₁.φ) :=
  (aInl_comm (latchMap n A) (tLatchMap m₁.φ)).trans ((congrArg
    (· ≫ aInr (latchMap n A) (tLatchMap m₁.φ)) h''.symm).trans (Category.assoc _ _ _))

/-- The comparison of pushouts. -/
noncomputable def poHom : actPushout (latchMap n A) (tLatchMap m₁.φ) ⟶
    actPushout (latchMap n A) (tLatchMap m₂.φ) :=
  aDesc _ _ (aInl _ _) (tLatchMap e.hom.φ ≫ aInr _ _) (poHom_w m₁ m₂ e h')

/-- The inverse comparison of pushouts. -/
noncomputable def poInv : actPushout (latchMap n A) (tLatchMap m₂.φ) ⟶
    actPushout (latchMap n A) (tLatchMap m₁.φ) :=
  aDesc _ _ (aInl _ _) (tLatchMap e.inv.φ ≫ aInr _ _) (poInv_w m₁ m₂ e h'')

lemma inl_poHom : aInl _ _ ≫ poHom m₁ m₂ e h' = aInl _ _ := aInl_desc _ _ _ _ (poHom_w m₁ m₂ e h')
lemma inr_poHom : aInr _ _ ≫ poHom m₁ m₂ e h' = tLatchMap e.hom.φ ≫ aInr _ _ :=
  aInr_desc _ _ _ _ (poHom_w m₁ m₂ e h')
lemma inl_poInv : aInl _ _ ≫ poInv m₁ m₂ e h'' = aInl _ _ := aInl_desc _ _ _ _ (poInv_w m₁ m₂ e h'')
lemma inr_poInv : aInr _ _ ≫ poInv m₁ m₂ e h'' = tLatchMap e.inv.φ ≫ aInr _ _ :=
  aInr_desc _ _ _ _ (poInv_w m₁ m₂ e h'')

end PO

/-- Invariance of `relLAct` under isomorphisms of extension data. -/
noncomputable def relLIso (m₁ : (extRes.{u} n).obj ((resLT (n + 1)).obj A) ⟶ d)
    (m₂ : (extRes.{u} n).obj ((resLT (n + 1)).obj A) ⟶ d') (e : d ≅ d') (h : m₁ ≫ e.hom = m₂) :
    CategoryTheory.Arrow.mk (relLAct m₁) ≅ CategoryTheory.Arrow.mk (relLAct m₂) :=
  have h' : tLatchMap m₁.φ ≫ tLatchMap e.hom.φ = tLatchMap m₂.φ := by
    rw [← tLatchMap_comp, ← ExtData.comp_φ, h]
  have h'' : tLatchMap m₂.φ ≫ tLatchMap e.inv.φ = tLatchMap m₁.φ := by
    rw [← h', Category.assoc, tLatchMap_iso, Category.comp_id]
  CategoryTheory.Arrow.isoMk
    { hom := poHom m₁ m₂ e h'
      inv := poInv m₁ m₂ e h''
      hom_inv_id := aDesc_hom_ext _ _
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (inl_poHom m₁ m₂ e h')).trans
          ((inl_poInv m₁ m₂ e h'').trans (Category.comp_id _).symm)))
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (inr_poHom m₁ m₂ e h')).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (inr_poInv m₁ m₂ e h'')).trans
            (((reassoc_of% (tLatchMap_iso e)) _).trans (Category.comp_id _).symm)))))
      inv_hom_id := aDesc_hom_ext _ _
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (inl_poInv m₁ m₂ e h'')).trans
          ((inl_poHom m₁ m₂ e h').trans (Category.comp_id _).symm)))
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (inr_poInv m₁ m₂ e h'')).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (inr_poHom m₁ m₂ e h')).trans
            (((reassoc_of% (tLatchMap_iso' e)) _).trans (Category.comp_id _).symm))))) }
    { hom := e.hom.z
      inv := e.inv.z
      hom_inv_id := (ExtData.comp_z _ _).symm.trans (congrArg ExtData.Hom.z e.hom_inv_id)
      inv_hom_id := (ExtData.comp_z _ _).symm.trans (congrArg ExtData.Hom.z e.inv_hom_id) }
    (aDesc_hom_ext _ _
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (inl_poHom m₁ m₂ e h')).trans
        ((relLAct_inl m₂).trans ((congrArg ExtData.Hom.z h).symm.trans
          ((congrArg (· ≫ e.hom.z) (relLAct_inl m₁)).symm.trans (Category.assoc _ _ _))))))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (inr_poHom m₁ m₂ e h')).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (relLAct_inr m₂)).trans
          (e.hom.wa.symm.trans ((congrArg (· ≫ e.hom.z) (relLAct_inr m₁)).symm.trans
            (Category.assoc _ _ _))))))))

lemma relMAct_fst (m : d ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj B)) :
    relMAct m ≫ aFst _ _ = m.z := aLift_fst _ _ _ _ (relM_w m)

lemma relMAct_snd (m : d ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj B)) :
    relMAct m ≫ aSnd _ _ = d.b := aLift_snd _ _ _ _ (relM_w m)

section PB

variable (m₁ : d ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj B))
  (m₂ : d' ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj B)) (e : d ≅ d')
  (h' : tMatchMap e.hom.φ ≫ tMatchMap m₂.φ = tMatchMap m₁.φ)
  (h'' : tMatchMap e.inv.φ ≫ tMatchMap m₁.φ = tMatchMap m₂.φ)

include h' in
lemma pbHom_w : aFst (matchMap n B) (tMatchMap m₁.φ) ≫ matchMap n B =
    (aSnd (matchMap n B) (tMatchMap m₁.φ) ≫ tMatchMap e.hom.φ) ≫ tMatchMap m₂.φ :=
  (aFst_comm _ _).trans (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h')).symm)

include h'' in
lemma pbInv_w : aFst (matchMap n B) (tMatchMap m₂.φ) ≫ matchMap n B =
    (aSnd (matchMap n B) (tMatchMap m₂.φ) ≫ tMatchMap e.inv.φ) ≫ tMatchMap m₁.φ :=
  (aFst_comm _ _).trans (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h'')).symm)

/-- The comparison of pullbacks. -/
noncomputable def pbHom : actPullback (matchMap n B) (tMatchMap m₁.φ) ⟶
    actPullback (matchMap n B) (tMatchMap m₂.φ) :=
  aLift _ _ (aFst _ _) (aSnd _ _ ≫ tMatchMap e.hom.φ) (pbHom_w m₁ m₂ e h')

/-- The inverse comparison of pullbacks. -/
noncomputable def pbInv : actPullback (matchMap n B) (tMatchMap m₂.φ) ⟶
    actPullback (matchMap n B) (tMatchMap m₁.φ) :=
  aLift _ _ (aFst _ _) (aSnd _ _ ≫ tMatchMap e.inv.φ) (pbInv_w m₁ m₂ e h'')

lemma pbHom_fst : pbHom m₁ m₂ e h' ≫ aFst _ _ = aFst _ _ :=
  aLift_fst _ _ _ _ (pbHom_w m₁ m₂ e h')
lemma pbHom_snd : pbHom m₁ m₂ e h' ≫ aSnd _ _ = aSnd _ _ ≫ tMatchMap e.hom.φ :=
  aLift_snd _ _ _ _ (pbHom_w m₁ m₂ e h')
lemma pbInv_fst : pbInv m₁ m₂ e h'' ≫ aFst _ _ = aFst _ _ :=
  aLift_fst _ _ _ _ (pbInv_w m₁ m₂ e h'')
lemma pbInv_snd : pbInv m₁ m₂ e h'' ≫ aSnd _ _ = aSnd _ _ ≫ tMatchMap e.inv.φ :=
  aLift_snd _ _ _ _ (pbInv_w m₁ m₂ e h'')

end PB

/-- Invariance of `relMAct` under isomorphisms of extension data. -/
noncomputable def relMIso (m₁ : d ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj B))
    (m₂ : d' ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj B)) (e : d ≅ d') (h : e.hom ≫ m₂ = m₁) :
    CategoryTheory.Arrow.mk (relMAct m₁) ≅ CategoryTheory.Arrow.mk (relMAct m₂) :=
  have h' : tMatchMap e.hom.φ ≫ tMatchMap m₂.φ = tMatchMap m₁.φ := by
    rw [← tMatchMap_comp, ← ExtData.comp_φ, h]
  have h'' : tMatchMap e.inv.φ ≫ tMatchMap m₁.φ = tMatchMap m₂.φ := by
    rw [← h', ← Category.assoc, tMatchMap_iso', Category.id_comp]
  CategoryTheory.Arrow.isoMk
    { hom := e.hom.z
      inv := e.inv.z
      hom_inv_id := (ExtData.comp_z _ _).symm.trans (congrArg ExtData.Hom.z e.hom_inv_id)
      inv_hom_id := (ExtData.comp_z _ _).symm.trans (congrArg ExtData.Hom.z e.inv_hom_id) }
    { hom := pbHom m₁ m₂ e h'
      inv := pbInv m₁ m₂ e h''
      hom_inv_id := aLift_hom_ext _ _
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pbInv_fst m₁ m₂ e h'')).trans
          ((pbHom_fst m₁ m₂ e h').trans (Category.id_comp _).symm)))
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pbInv_snd m₁ m₂ e h'')).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pbHom_snd m₁ m₂ e h')).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tMatchMap_iso e)).trans
              ((Category.comp_id _).trans (Category.id_comp _).symm)))))))
      inv_hom_id := aLift_hom_ext _ _
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pbHom_fst m₁ m₂ e h')).trans
          ((pbInv_fst m₁ m₂ e h'').trans (Category.id_comp _).symm)))
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pbHom_snd m₁ m₂ e h')).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pbInv_snd m₁ m₂ e h'')).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tMatchMap_iso' e)).trans
              ((Category.comp_id _).trans (Category.id_comp _).symm))))))) }
    (aLift_hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (e.hom.z ≫ ·) (relMAct_fst m₂)).trans
        ((congrArg ExtData.Hom.z h).trans ((relMAct_fst m₁).symm.trans
          ((congrArg (relMAct m₁ ≫ ·) (pbHom_fst m₁ m₂ e h')).symm.trans
            (Category.assoc _ _ _).symm)))))
      ((Category.assoc _ _ _).trans ((congrArg (e.hom.z ≫ ·) (relMAct_snd m₂)).trans
        (e.hom.wb.trans ((congrArg (· ≫ tMatchMap e.hom.φ) (relMAct_snd m₁)).symm.trans
          ((Category.assoc _ _ _).trans ((congrArg (relMAct m₁ ≫ ·)
            (pbHom_snd m₁ m₂ e h')).symm.trans (Category.assoc _ _ _).symm)))))))

end Rel

end StableAdams.SectionedFibrationClassification.BFGamma
