module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.ConstantSections
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.ZeroSectionFunctor
public import StableAdams.AlgebraicTopology.HomotopyLimit.UnderCategory
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseReplacement
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Presentable.Type
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coupled replacement on `RigC`-diagrams

All constructions are functors `RigSObj ⥤ (RigC ⥤ sSet)` (so functoriality in `A` is automatic):

* `BcF A = Ψ(cst 𝓑'_A)` with `𝓑'_A = bfGraded A.zeroGraded` the BF replacement of the zero section, and
  `ρF : Ψ A → Ψ(cst 𝓑'_A)` induced by the zero-section retraction and the BF unit (`rb`);
* `YF A = Ψ A ⊔_{zF ⋙ Ψ A} Ψ(cst 𝓑'_A)` (pushout along the zero-section inclusion `ιF` and `βF`), with
  `pF : Y → Ψ(cst 𝓑')`;
* `Y'F A` the functorial (trivial cofibration, fibration) factorization of `pF`, objectwise (`ffd`, `iF`, `ppF`);
* `MSF A = MS Y'_A` (homotopy limits over under-categories) with the constant map `cstF`;
* **`RXF A = MS Y'_A ×_{zF ⋙ MS Y'_A} Ψ(cst 𝓑'_A)`** (pullback of the restriction to zero objects `res0F` and
  `q0F = (section ≫ cst)` at zero objects), and the coupled unit **`ηF : Ψ A → RX_A`** (`pullback.lift xF ρF xF_w`;
  the compatibility reduces to the pushout square at zero objects, `inl_zObj`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

set_option synthInstance.maxHeartbeats 400000 in
instance hasPushouts_F : HasPushouts (RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u})) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance hasPullbacks_F : HasPullbacks (RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u})) := inferInstance

/-- The graded BF replacement of the zero section. -/
abbrev Bp (A : RigSObj.{u}) : GradedGamma.{u} := bfGraded A.X.zeroGraded

/-- The zero-section map of graded Γ-spaces. -/
abbrev zN {A B : RigSObj.{u}} (h : A ⟶ B) : GradedHom A.X.zeroGraded B.X.zeroGraded :=
  RigSHom.zeroNatGraded (show RigSHom A.X B.X from h)

theorem zN_id (A : RigSObj.{u}) : zN (𝟙 A) = GradedHom.id _ := rfl

theorem zN_comp {A B C : RigSObj.{u}} (h : A ⟶ B) (k : B ⟶ C) : zN (h ≫ k) = (zN h).comp (zN k) := rfl

/-- **The base diagram** `A ↦ Ψ(cst 𝓑'_A)`. -/
def BcF : RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u}) where
  obj A := Psi (cstObj (Bp A))
  map h := PsiMap (cstHom (bfMap (zN h)))
  map_id A := by
    rw [zN_id, bfMap_id, cstHom_id]
    exact PsiF.map_id _
  map_comp h k := by
    rw [zN_comp, bfMap_comp, cstHom_comp]
    exact PsiF.map_comp _ _

/-- The map `A → cst 𝓑'_A` of Γ-spaces with rigid sections. -/
abbrev rb (A : RigSObj.{u}) : A ⟶ cstObj (Bp A) := retr0 A ≫ cstHom (bfEta A.X.zeroGraded)

theorem rb_natural {A B : RigSObj.{u}} (h : A ⟶ B) : h ≫ rb B = rb A ≫ cstHom (bfMap (zN h)) := by
  rw [← Category.assoc, ← retr0_natural, Category.assoc, Category.assoc, ← cstHom_comp, ← cstHom_comp,
    bfEta_natural]

/-- `ρ : Ψ A → Ψ(cst 𝓑'_A)`. -/
def ρF : PsiF ⟶ BcF where
  app A := PsiMap (rb A)
  naturality A B h := by
    change PsiF.map h ≫ PsiF.map (rb B) = PsiF.map (rb A) ≫ PsiF.map (cstHom (bfMap (zN h)))
    rw [← PsiF.map_comp, ← PsiF.map_comp, rb_natural]

theorem Psi_cst_i0 (G : GradedGamma.{u}) (a : RigC.{u}) : (Psi (cstObj G)).map (i0 a) = 𝟙 _ :=
  Psi_cst_rig G a.as.I _

theorem Psi_cst_r0 (G : GradedGamma.{u}) (a : RigC.{u}) : (Psi (cstObj G)).map (r0 a) = 𝟙 _ :=
  Psi_cst_rig G a.as.I _

/-- The degree-zero part `A ↦ zF ⋙ Ψ A`. -/
def ZPF : RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u}) := PsiF ⋙ (Functor.whiskeringLeft _ _ _).obj zF

/-- The inclusion of the degree-zero part `zF ⋙ Ψ A → Ψ A`. -/
def ιA (A : RigSObj.{u}) : zF ⋙ Psi A ⟶ Psi A where
  app a := (Psi A).map (i0 a)
  naturality a b f := by
    exact ((Psi A).map_comp _ _).symm.trans ((congrArg (Psi A).map (iNat.naturality f)).trans ((Psi A).map_comp _ _))

def ιF : ZPF ⟶ PsiF where
  app := ιA
  naturality _ _ h := NatTrans.ext (funext fun a => ((PsiMap h).naturality (i0 a)).symm)

/-- Identity comparison `zF ⋙ Ψ(cst G) → Ψ(cst G)`. -/
def zcst (G : GradedGamma.{u}) : zF ⋙ Psi (cstObj G) ⟶ Psi (cstObj G) where
  app _ := 𝟙 _
  naturality a b f := by
    change (Psi (cstObj G)).map (i0 a ≫ f ≫ r0 b) ≫ 𝟙 _ = 𝟙 _ ≫ (Psi (cstObj G)).map f
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Psi_cst_i0, Psi_cst_r0]
    exact ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _))).trans (Category.id_comp _).symm

/-- Identity comparison `Ψ(cst G) → zF ⋙ Ψ(cst G)`. -/
def zcst' (G : GradedGamma.{u}) : Psi (cstObj G) ⟶ zF ⋙ Psi (cstObj G) where
  app _ := 𝟙 _
  naturality a b f := by
    change (Psi (cstObj G)).map f ≫ 𝟙 _ = 𝟙 _ ≫ (Psi (cstObj G)).map (i0 a ≫ f ≫ r0 b)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Psi_cst_i0, Psi_cst_r0]
    exact (Category.comp_id _).trans (((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))).symm)

/-- `β : zF ⋙ Ψ A → Ψ(cst 𝓑'_A)`. -/
def βF : ZPF ⟶ BcF where
  app A := Functor.whiskerLeft zF (ρF.app A) ≫ zcst (Bp A)
  naturality A B h := NatTrans.ext <| funext fun a => by
    change (PsiMap h).app (zObj a) ≫ (PsiMap (rb B)).app (zObj a) ≫ 𝟙 _ =
      ((PsiMap (rb A)).app (zObj a) ≫ 𝟙 _) ≫ (PsiMap (cstHom (bfMap (zN h)))).app a
    rw [Category.comp_id, Category.comp_id]
    exact congrArg (fun t => NatTrans.app t (zObj a)) (ρF.naturality h)

set_option synthInstance.maxHeartbeats 400000 in
instance hasPushout_ιβ : HasPushout ιF βF := hasPushouts_F.has_colimit (span ιF βF)

/-- **The glued diagram** `Y_A = Ψ A ⊔_{zF ⋙ Ψ A} Ψ(cst 𝓑'_A)`. -/
abbrev YF : RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u}) := pushout ιF βF

theorem ι_ρ : ιF ≫ ρF = βF ≫ 𝟙 BcF := NatTrans.ext <| funext fun A => NatTrans.ext <| funext fun a => by
  change (Psi A).map (i0 a) ≫ (PsiMap (rb A)).app a = ((PsiMap (rb A)).app (zObj a) ≫ 𝟙 _) ≫ 𝟙 _
  rw [(PsiMap (rb A)).naturality, Psi_cst_i0]
  exact (Category.comp_id _).trans (Category.comp_id _).symm

/-- `p : Y_A → Ψ(cst 𝓑'_A)`. -/
def pF : YF ⟶ BcF := pushout.desc ρF (𝟙 BcF) ι_ρ

/-- The functorial (trivial cofibration, fibration) factorization in `RigC.{u} ⥤ sSet`. -/
abbrev ffd := functorialFactorizationData ((trivialCofibrations SSet.{u}).functorCategory RigC.{u})
  ((fibrations SSet.{u}).functorCategory RigC.{u})

/-- `A ↦ (Y_A → Ψ(cst 𝓑'_A))` as arrows. -/
def arrF : RigSObj.{u} ⥤ Arrow (RigC.{u} ⥤ SSet.{u}) where
  obj A := Arrow.mk (pF.app A)
  map h := Arrow.homMk (YF.map h) (BcF.map h) (pF.naturality h)
  map_id A := by ext <;> simp
  map_comp h k := by ext <;> simp

/-- **The objectwise Kan replacement** `Y'_A`. -/
abbrev Y'F : RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u}) := arrF ⋙ ffd.Z

def iF : YF ⟶ Y'F where
  app A := ffd.i.app (arrF.obj A)
  naturality _ _ h := ffd.i.naturality (arrF.map h)

def ppF : Y'F ⟶ BcF where
  app A := ffd.p.app (arrF.obj A)
  naturality _ _ h := ffd.p.naturality (arrF.map h)

/-- `Y ↦ MS Y` as a functor. -/
def MSFun : (RigC.{u} ⥤ SSet.{u}) ⥤ (RigC.{u} ⥤ SSet.{u}) where
  obj := Holim.MS
  map := Holim.MSpost
  map_id _ := NatTrans.ext (funext fun _ => Holim.post_id _)
  map_comp φ ψ := NatTrans.ext (funext fun _ => Holim.post_comp φ ψ _)

/-- `A ↦ MS Y'_A`. -/
abbrev MSF : RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u}) := Y'F ⋙ MSFun

def cstF : Y'F ⟶ MSF where
  app A := Holim.cstNat (Y'F.obj A)
  naturality _ _ h := (Holim.cstNat_post (Y'F.map h)).symm

/-- `A ↦ zF ⋙ MS Y'_A`. -/
abbrev MSZF : RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u}) := MSF ⋙ (Functor.whiskeringLeft _ _ _).obj zF

/-- Restriction to zero objects `MS Y'(a) → MS Y'(zF a)`. -/
def res0A (Y : RigC.{u} ⥤ SSet.{u}) : Holim.MS Y ⟶ zF ⋙ Holim.MS Y where
  app a := (Holim.MS Y).map (r0 a)
  naturality a b f := by
    exact ((Holim.MS Y).map_comp _ _).symm.trans ((congrArg (Holim.MS Y).map (rNat.naturality f)).trans
      ((Holim.MS Y).map_comp _ _))

def res0F : MSF ⟶ MSZF where
  app A := res0A (Y'F.obj A)
  naturality _ _ h := NatTrans.ext (funext fun a => ((Holim.MSpost (Y'F.map h)).naturality (r0 a)).symm)

/-- The section `Ψ(cst 𝓑'_A) → Y'_A`. -/
def sF : BcF ⟶ Y'F := pushout.inr ιF βF ≫ iF

/-- `q₀ : Ψ(cst 𝓑'_A) → zF ⋙ MS Y'_A`. -/
def q0F : BcF ⟶ MSZF where
  app A := zcst' (Bp A) ≫ Functor.whiskerLeft zF (sF.app A ≫ cstF.app A)
  naturality A B h := NatTrans.ext <| funext fun a => by
    change (BcF.map h).app a ≫ 𝟙 _ ≫ ((sF.app B ≫ cstF.app B).app (zObj a)) =
      (𝟙 _ ≫ (sF.app A ≫ cstF.app A).app (zObj a)) ≫ (MSF.map h).app (zObj a)
    erw [Category.id_comp, Category.id_comp]
    exact congrArg (fun t => NatTrans.app t (zObj a)) ((sF ≫ cstF).naturality h)

set_option synthInstance.maxHeartbeats 400000 in
instance hasPullback_rq : HasPullback res0F q0F := hasPullbacks_F.has_limit (cospan res0F q0F)

/-- **The coupled replacement** `RX_A = MS Y'_A ×_{zF ⋙ MS Y'_A} Ψ(cst 𝓑'_A)`. -/
abbrev RXF : RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u}) := pullback res0F q0F

/-- The `Ψ A`-component of `η'`. -/
abbrev xF : PsiF ⟶ MSF := pushout.inl ιF βF ≫ iF ≫ cstF

theorem i0_zObj (a : RigC.{u}) : i0 (zObj a) = 𝟙 _ := by
  change rigC _ _ = _
  rw [show (incl (zeroRS_le a.as.n (zeroRS a.as.n)) : zeroRS a.as.n ⟶ zeroRS a.as.n) = 𝟙 _ from
    RigidSubset.hom_ext rfl, rig_id]

theorem inl_zObj (A : RigSObj.{u}) (a : RigC.{u}) :
    ((pushout.inl ιF βF).app A).app (zObj a) = (PsiMap (rb A)).app (zObj a) ≫ ((pushout.inr ιF βF).app A).app (zObj a) := by
  have h := congrArg (fun t => NatTrans.app (NatTrans.app t A) (zObj a)) (pushout.condition (f := ιF) (g := βF))
  simp only [NatTrans.comp_app] at h
  change (Psi A).map (i0 (zObj a)) ≫ _ = ((PsiMap (rb A)).app (zObj (zObj a)) ≫ 𝟙 _) ≫ _ at h
  rw [i0_zObj, CategoryTheory.Functor.map_id] at h
  erw [Category.id_comp, Category.comp_id] at h
  exact h

theorem xF_zObj (A : RigSObj.{u}) (a : RigC.{u}) :
    (xF.app A).app (zObj a) = (PsiMap (rb A)).app (zObj a) ≫ (sF.app A ≫ cstF.app A).app (zObj a) := by
  change ((pushout.inl ιF βF).app A).app (zObj a) ≫ (iF.app A).app (zObj a) ≫ (cstF.app A).app (zObj a) =
    (PsiMap (rb A)).app (zObj a) ≫ ((pushout.inr ιF βF).app A).app (zObj a) ≫ (iF.app A).app (zObj a) ≫
      (cstF.app A).app (zObj a)
  rw [inl_zObj]
  exact Category.assoc _ _ _

theorem rb_r0 (A : RigSObj.{u}) (a : RigC.{u}) :
    (PsiMap (rb A)).app a = (Psi A).map (r0 a) ≫ (PsiMap (rb A)).app (zObj a) := by
  have h := (PsiMap (rb A)).naturality (r0 a)
  rw [Psi_cst_r0] at h
  exact (Category.comp_id _).symm.trans h.symm

theorem xF_w : xF ≫ res0F = ρF ≫ q0F := NatTrans.ext <| funext fun A => NatTrans.ext <| funext fun a => by
  have h1 : (xF.app A).app a ≫ (Holim.MS (Y'F.obj A)).map (r0 a) = (Psi A).map (r0 a) ≫ (xF.app A).app (zObj a) :=
    ((xF.app A).naturality (r0 a)).symm
  change (xF.app A).app a ≫ (Holim.MS (Y'F.obj A)).map (r0 a) =
    (PsiMap (rb A)).app a ≫ 𝟙 _ ≫ (sF.app A ≫ cstF.app A).app (zObj a)
  refine h1.trans ?_
  rw [xF_zObj, rb_r0 A a]
  erw [Category.id_comp]
  exact (Category.assoc _ _ _).symm

/-- **The coupled unit** `η' : Ψ A → RX_A`. -/
def ηF : PsiF ⟶ RXF := pullback.lift xF ρF xF_w

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
