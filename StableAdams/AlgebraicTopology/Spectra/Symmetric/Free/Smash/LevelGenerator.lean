module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Adjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Subspectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelNaturality
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelStructureMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The generator of `F_mB ∧_𝕊 F₀K ≅ F_m(B ∧ K)` in the level isomorphism

`unit_freeSmashIso_inv_levIso`: the degree-`m` generator `B ∧ K → F_m(B ∧ K)_m` (the unit of
`F_m ⊣ ev_m`), transported along `freeSmashIso m B K` and the level isomorphism
`(F_mB ∧_𝕊 F₀K)_m ≅ (F_mB)_m ∧ K` (`levIso`), is the generator of `F_mB` smashed with `K`:
`[b ∧ k] ↦ [b] ∧ k`.  This identifies the two independent descriptions of `F_mB ∧_𝕊 F₀K`
(by free generators, and levelwise).
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel
open scoped DayFunctor

local notation "𝔽" => FiniteBijection
local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

namespace VEnr

lemma rightUnitor_inv_mk (m : ℕ) : (ρ_ (𝔪 m)).inv = 𝟙 _ :=
  FiniteBijection.hom_ext fun _ => rfl

lemma seq_hom_inv_app {X Y : SymmetricSequence.{0}} (e : X ≅ Y) (x : 𝔽) :
    e.hom.natTrans.app x ≫ e.inv.natTrans.app x = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← DayFunctor.comp_natTrans, e.hom_inv_id]
  rfl

private lemma app_comp₂ {X₀ X₁ X₂ : SymmetricSequence.{0}} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (x : 𝔽) :
    (a ≫ b).natTrans.app x = a.natTrans.app x ≫ b.natTrans.app x := rfl

private lemma app_comp₃ {X₀ X₁ X₂ X₃ : SymmetricSequence.{0}} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (x : 𝔽) :
    (a ≫ b ≫ c).natTrans.app x = a.natTrans.app x ≫ b.natTrans.app x ≫ c.natTrans.app x := rfl

private lemma app_comp₄ {X₀ X₁ X₂ X₃ X₄ : SymmetricSequence.{0}} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (x : 𝔽) :
    (a ≫ b ≫ c ≫ d).natTrans.app x =
      a.natTrans.app x ≫ b.natTrans.app x ≫ c.natTrans.app x ≫ d.natTrans.app x := rfl

private lemma heq_comp {C : Type*} [Category C] {N0 N1 N2 E0 E1 E2 : C}
    {f : N0 ⟶ N1} {g : N1 ⟶ N2} {f' : E0 ⟶ E1} {g' : E1 ⟶ E2}
    (e0 : N0 = E0) (e1 : N1 = E1) (e2 : N2 = E2)
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst e0 e1 e2
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private lemma heq_id {C : Type*} [Category C] {N E : C} (e : N = E) : HEq (𝟙 N) (𝟙 E) := by
  subst e
  rfl

private lemma eq_of_heq_sides {C : Type*} [Category C] {N0 N1 E0 E1 : C}
    {l r : N0 ⟶ N1} {l' r' : E0 ⟶ E1} (h : l = r) (e0 : N0 = E0) (e1 : N1 = E1)
    (hl : HEq l l') (hr : HEq r r') : l' = r' := by
  subst e0 e1
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  exact h

private lemma heq_app {X Y : SymmetricSequence.{0}} {φ : X ⟶ Y} {x x' : 𝔽} (hx : x = x') :
    HEq (φ.natTrans.app x) (φ.natTrans.app x') := by
  subst hx
  rfl

/-- `X ⊙ F₀^{seq}S⁰ ≅ X` on the Day unit with the degree-zero generator. -/
lemma unitR_gen (Y : SymmetricSequence.{0}) (m : ℕ) :
    Y.functor.obj (𝔪 m) ◁ ιz (𝟙_ PointedSSet.{0}) ≫ (DayFunctor.η Y (Yk 0)).app (𝔪 m, 𝔪 0) ≫
      (unitR Y).hom.natTrans.app (𝔪 m ⊗ 𝔪 0) = (ρ_ _).hom := by
  have e1 : (unitR Y).hom.natTrans.app (𝔪 m ⊗ 𝔪 0) =
      (Y ◁ unitSeqIso.hom).natTrans.app (𝔪 m ⊗ 𝔪 0) ≫ (ρ_ Y).hom.natTrans.app (𝔪 m ⊗ 𝔪 0) := rfl
  rw [e1, DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc, ← whiskerLeft_comp_assoc,
    ιz_unitSeqIso]
  have h := DayFunctor.whiskerLeft_ν_comp_η_app_comp_rightUnitor_hom_natTrans_app Y (𝔪 m)
  rw [rightUnitor_inv_mk, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- The degree-`m` generator of `seqFree m (B ∧ K)` through `freeTensorIso`. -/
lemma ι_freeTensorIso_inv (m : ℕ) (B K : PointedSSet.{0}) :
    Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B ⊗ K) (𝟙 _) ≫
        (freeTensorIso m 0 B K).inv.natTrans.app (𝔪 m) =
      genPair m 0 B K ≫ (DayFunctor.η _ _).app (𝔪 m, 𝔪 0) := by
  have h : genPair m 0 B K ≫ (DayFunctor.η _ _).app (𝔪 m, 𝔪 0) ≫
      (freeTensorIso m 0 B K).hom.natTrans.app (𝔪 m ⊗ 𝔪 0) =
        Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B ⊗ K) (𝟙 _) := by
    have h0 := freeTensorIso_spec m 0 B K
    rw [freeTensorHomEquiv_apply'] at h0
    refine h0.trans ?_
    change (seqFreeAdj m).homEquiv _ _ (𝟙 _) = _
    rw [Adjunction.homEquiv_unit, seqFreeAdj_unit_app]
    exact Category.comp_id _
  refine (congrArg (· ≫ (freeTensorIso m 0 B K).inv.natTrans.app (𝔪 m)) h.symm).trans ?_
  simp only [Category.assoc]
  erw [seq_hom_inv_app]
  exact congrArg (genPair m 0 B K ≫ ·) (Category.comp_id _)

/-- The shape of the core computation, with all objects abstract. -/
lemma core_abs {B K Yz S Ym W D D' E : PointedSSet.{0}} (ιB : B ⟶ Ym) (ιz' : K ⟶ Yz)
    (ιS : 𝟙_ PointedSSet.{0} ⟶ S) (psi0 : Yz ⟶ S ⊗ K) (hpsi : ιz' ≫ psi0 = (λ_ K).inv ≫ ιS ▷ K)
    (ιBK : B ⊗ K ⟶ W) (inv : W ⟶ D) (η1 : Ym ⊗ Yz ⟶ D) (h1 : ιBK ≫ inv = (ιB ⊗ₘ ιz') ≫ η1)
    (wl : D ⟶ D') (η2 : Ym ⊗ (S ⊗ K) ⟶ D') (h2 : η1 ≫ wl = Ym ◁ psi0 ≫ η2)
    (dps : D' ⟶ E ⊗ K) (η3 : Ym ⊗ S ⟶ E) (h3 : η2 ≫ dps = (α_ Ym S K).inv ≫ η3 ▷ K)
    (ur : E ⟶ Ym) (h4 : Ym ◁ ιS ≫ η3 ≫ ur = (ρ_ Ym).hom) :
    ιBK ≫ inv ≫ wl ≫ dps ≫ ur ▷ K = ιB ▷ K := by
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, MonoidalCategory.tensorHom_def, Category.assoc,
    ← whiskerLeft_comp_assoc, hpsi, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, ← comp_whiskerRight, h4]
  simp

/-- The core computation on symmetric sequences. -/
lemma core_gen (m : ℕ) (B K : PointedSSet.{0}) :
    Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B ⊗ K) (𝟙 _) ≫
        (freeTensorIso m 0 B K).inv.natTrans.app (𝔪 m) ≫
          ((seqFree m).obj B ◁ (seqFreeSmashIso 0 K).hom).natTrans.app (𝔪 m) ≫
            (dayPtSmashSeqIso K ((seqFree m).obj B) (Yk 0)).hom.natTrans.app (𝔪 m) ≫
              ((unitR ((seqFree m).obj B)).hom.natTrans.app (𝔪 m) ▷ K) =
      Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B) (𝟙 _) ▷ K := by
  apply core_abs
  case ιz' => exact ιz K
  case ιS => exact ιz (𝟙_ PointedSSet.{0})
  case psi0 => exact (seqFreeSmashIso 0 K).hom.natTrans.app (𝔪 0)
  case η1 => exact ηd (fX m B) (fY 0 K) (𝔪 m) (𝔪 0)
  case η2 => exact ηd ((seqFree m).obj B) (ptSmash K (Yk 0)) (𝔪 m) (𝔪 0)
  case η3 => exact ηd ((seqFree m).obj B) (Yk 0) (𝔪 m) (𝔪 0)
  case hpsi =>
    exact eq_of_heq_sides (ι_psiApp 0 K (𝔪 0) (𝟙 _)) rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl HEq.rfl) (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  case h1 =>
    exact eq_of_heq_sides (ι_freeTensorIso_inv m B K) rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl HEq.rfl) (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  case h2 =>
    exact eq_of_heq_sides
      (ηd_whiskerLeft ((seqFree m).obj B) (seqFreeSmashIso 0 K).hom (𝔪 m) (𝔪 0)) rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl (heq_app rfl)) (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  case h3 =>
    exact eq_of_heq_sides (η_dps K ((seqFree m).obj B) (Yk 0) (𝔪 m) (𝔪 0)) rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl (heq_app rfl)) (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  case h4 =>
    exact eq_of_heq_sides (unitR_gen ((seqFree m).obj B) m) rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl (heq_app rfl))) HEq.rfl

/-- The assembly of the generator formula, with all objects abstract. -/
lemma m2_abs {B K W W1 W2 W3 R T Dy D' Ex Ey Ym Xm : PointedSSet.{0}}
    (ι : B ⊗ K ⟶ W) (gW : W ⟶ W1) (f1 : W1 ⟶ W2) (f2 : W2 ⟶ W3) (f3 : W3 ⟶ R) (rK : R ⟶ W3)
    (h0 : f3 ≫ rK = 𝟙 _) (wK : W3 ⟶ D') (dK : D' ⟶ Ex ⊗ K) (uX : Ex ⟶ Xm)
    (t : W ⟶ T) (yp : T ⟶ Dy) (gp : Dy ⟶ D') (hA : gW ≫ f1 ≫ f2 ≫ wK = t ≫ yp ≫ gp)
    (dKY : Dy ⟶ Ey ⊗ K) (g0 : Ey ⟶ Ex) (hB : gp ≫ dK = dKY ≫ g0 ▷ K)
    (uY : Ey ⟶ Ym) (gY : Ym ⟶ Xm) (hC : g0 ≫ uX = uY ≫ gY)
    (ιB : B ⟶ Ym) (hD : ι ≫ t ≫ yp ≫ dKY ≫ uY ▷ K = ιB ▷ K) :
    (ι ≫ gW) ≫ (f1 ≫ f2 ≫ f3) ≫ (rK ≫ wK ≫ dK ≫ uX ▷ K) = (ιB ≫ gY) ▷ K := by
  simp only [Category.assoc]
  rw [reassoc_of% h0, reassoc_of% hA, reassoc_of% hB, ← comp_whiskerRight, hC, comp_whiskerRight,
    reassoc_of% hD, comp_whiskerRight]

/-- The free-module unit is natural. -/
lemma gU_natural {Y Y' : SymmetricSequence.{0}} (g : Y ⟶ Y') : gU Y ≫ 𝕊 ◁ g = g ≫ gU Y' := by
  rw [gU_def, gU_def, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

lemma gU_tensor (Y Z : SymmetricSequence.{0}) : gU (Y ⊗ Z) ≫ (α_ 𝕊 Y Z).inv = gU Y ▷ Z := by
  rw [gU_def, gU_def, Category.assoc, associator_inv_naturality_left, leftUnitor_tensor_inv,
    Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

/-- Step (A) on symmetric sequences. -/
lemma seq_stepA (m : ℕ) (B K : PointedSSet.{0}) :
    gU ((seqFree m).obj (B ⊗ K)) ≫ 𝕊 ◁ (freeTensorIso m 0 B K).inv ≫
        (α_ 𝕊 ((seqFree m).obj B) ((seqFree 0).obj K)).inv ≫
          (𝕊 ⊗ (seqFree m).obj B) ◁ (seqFreeSmashIso 0 K).hom =
      (freeTensorIso m 0 B K).inv ≫ (seqFree m).obj B ◁ (seqFreeSmashIso 0 K).hom ≫
        gU ((seqFree m).obj B) ▷ ptSmash K (Yk 0) := by
  rw [reassoc_of% (gU_natural (Y := (seqFree m).obj (B ⊗ K)) (freeTensorIso m 0 B K).inv),
    reassoc_of% (gU_tensor _ _), whisker_exchange]

private lemma heq_ev_unitR {m : ℕ} {Z Z' : SymmetricSequence.{0}} (h : Z = Z') :
    HEq ((unitR Z).hom.natTrans.app (𝔪 m)) ((evSeq m).map (unitR Z').hom) := by
  subst h
  rfl

private lemma heq_ev_whiskerLeft {m : ℕ} {Z Z' F P : SymmetricSequence.{0}} {g : F ⟶ P}
    (h : Z = Z') : HEq ((Z ◁ g).natTrans.app (𝔪 m)) ((evSeq m).map (Z' ◁ g)) := by
  subst h
  rfl

private lemma heq_whiskerRight {X Y Y' K : PointedSSet.{0}} {f : X ⟶ Y} {f' : X ⟶ Y'}
    (e : Y = Y') (h : HEq f f') : HEq (f ▷ K) (f' ▷ K) := by
  subst e
  obtain rfl := eq_of_heq h
  rfl

private lemma m2_abs' {B K W W1 W2 W3 R T Dy D' Ex Ey Ym Xm P : PointedSSet.{0}}
    {ι : B ⊗ K ⟶ W} {gW : W ⟶ W1} {f1 : W1 ⟶ W2} {f2 : W2 ⟶ W3} {f3 : W3 ⟶ R} {rK : R ⟶ W3}
    {wK : W3 ⟶ D'} {dK : D' ⟶ Ex ⊗ K} {uX : Ex ⟶ Xm} {uXK : Ex ⊗ K ⟶ P}
    {t : W ⟶ T} {yp : T ⟶ Dy} {gp : Dy ⟶ D'} {dKY : Dy ⟶ Ey ⊗ K} {g0 : Ey ⟶ Ex}
    {uY : Ey ⟶ Ym} {gY : Ym ⟶ Xm} {ιB : B ⟶ Ym} {rhs : B ⊗ K ⟶ P}
    (hr : HEq ((ιB ≫ gY) ▷ K) rhs) (eP : Xm ⊗ K = P) (huX : HEq (uX ▷ K) uXK)
    (h0 : f3 ≫ rK = 𝟙 _) (hA : gW ≫ f1 ≫ f2 ≫ wK = t ≫ yp ≫ gp)
    (hB : gp ≫ dK = dKY ≫ g0 ▷ K) (hC : g0 ≫ uX = uY ≫ gY)
    (hD : ι ≫ t ≫ yp ≫ dKY ≫ uY ▷ K = ιB ▷ K) :
    (ι ≫ gW) ≫ (f1 ≫ f2 ≫ f3) ≫ (rK ≫ wK ≫ dK ≫ uXK) = rhs := by
  subst eP
  obtain rfl := eq_of_heq huX
  obtain rfl := eq_of_heq hr
  exact m2_abs ι gW f1 f2 f3 rK h0 wK dK uX t yp gp hA dKY g0 hB uY gY hC ιB hD

private lemma seq_stepA_app {Y S F P : SymmetricSequence.{0}} (a : Y ⟶ S ⊗ F) (h : F ⟶ P)
    (x : 𝔽) :
    (gU Y).natTrans.app x ≫ (𝕊 ◁ a).natTrans.app x ≫ (α_ 𝕊 S F).inv.natTrans.app x ≫
        ((𝕊 ⊗ S) ◁ h).natTrans.app x =
      a.natTrans.app x ≫ (S ◁ h).natTrans.app x ≫ (gU S ▷ P).natTrans.app x := by
  have e : gU Y ≫ 𝕊 ◁ a ≫ (α_ 𝕊 S F).inv ≫ (𝕊 ⊗ S) ◁ h = a ≫ S ◁ h ≫ gU S ▷ P := by
    rw [reassoc_of% (gU_natural a), reassoc_of% (gU_tensor _ _), whisker_exchange]
  exact (app_comp₄ _ _ _ _ x).symm.trans
    ((congrArg (fun φ => φ.natTrans.app x) e).trans (app_comp₃ _ _ _ x))

private lemma unitR_natural_app {X X' : SymmetricSequence.{0}} (g : X ⟶ X') (x : 𝔽) :
    (g ▷ Yk 0).natTrans.app x ≫ (unitR X').hom.natTrans.app x =
      (unitR X).hom.natTrans.app x ≫ g.natTrans.app x :=
  (app_comp₂ _ _ x).symm.trans
    ((congrArg (fun φ => φ.natTrans.app x) (unitR_natural g)).trans (app_comp₂ _ _ x))

lemma unit_gen_expanded (m : ℕ) (B K : PointedSSet.{0}) :
    (Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B ⊗ K) (𝟙 _) ≫
        ((λ_ ((seqFree m).obj (B ⊗ K))).inv ≫
          (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝕊) ▷ (seqFree m).obj (B ⊗ K)).natTrans.app (𝔪 m)) ≫
      ((𝕊 ◁ (freeTensorIso m 0 B K).inv).natTrans.app (𝔪 m) ≫
        (α_ 𝕊 ((seqFree m).obj B) ((seqFree 0).obj K)).inv.natTrans.app (𝔪 m) ≫
          (relFreeIso 𝕊 ((freeSpectrum m).obj B) ((seqFree 0).obj K)).inv.hom.natTrans.app (𝔪 m)) ≫
      (rK m ((freeSpectrum m).obj B) K ≫ wK m ((freeSpectrum m).obj B) K ≫
        dK m ((freeSpectrum m).obj B) K ≫ uK m ((freeSpectrum m).obj B) K) =
      (Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B) (𝟙 _) ≫
        ((λ_ ((seqFree m).obj B)).inv ≫
          (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝕊) ▷ (seqFree m).obj B).natTrans.app (𝔪 m)) ▷ K := by
  have hA := seq_stepA_app (Y := (seqFree m).obj (B ⊗ K)) (S := (seqFree m).obj B)
    (F := (seqFree 0).obj K) (freeTensorIso m 0 B K).inv (seqFreeSmashIso 0 K).hom (𝔪 m)
  have hB := (NatTrans.comp_app _ _ _).symm.trans ((NatTrans.congr_app
    (dayPtSmashIso_natural_left K (gU ((seqFree m).obj B)) (Yk 0)) (𝔪 m)).trans
      (NatTrans.comp_app _ _ _))
  have hC := unitR_natural_app (gU ((seqFree m).obj B)) (𝔪 m)
  have h0 := seq_hom_inv_app
    ((Mod.forget 𝕊).mapIso (relFreeIso 𝕊 ((freeSpectrum m).obj B) ((seqFree 0).obj K)).symm) (𝔪 m)
  apply m2_abs'
  case hr => exact HEq.rfl
  case eP => rfl
  case huX => exact heq_whiskerRight rfl HEq.rfl
  case h0 =>
    exact eq_of_heq_sides h0 rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl) (heq_id rfl)
  case hA =>
    exact eq_of_heq_sides hA rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl
        (heq_comp rfl rfl rfl HEq.rfl (heq_ev_whiskerLeft rfl))))
      (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))
  case hC =>
    exact eq_of_heq_sides hC rfl rfl (heq_comp rfl rfl rfl HEq.rfl (heq_ev_unitR rfl))
      (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  case hB =>
    exact eq_of_heq_sides hB rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
      (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  case hD =>
    exact eq_of_heq_sides (core_gen m B K) rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl
        (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))))
      HEq.rfl

lemma ev_inv_trans (m : ℕ) {X Y Z W : SymmetricSpectrum} (a : X ≅ Y) (b : Y ≅ Z) (c : Z ≅ W) :
    (evSpectrum m).map (a ≪≫ b ≪≫ c).inv =
      c.inv.hom.natTrans.app (𝔪 m) ≫ b.inv.hom.natTrans.app (𝔪 m) ≫ a.inv.hom.natTrans.app (𝔪 m) :=
  rfl

lemma freeModuleFunctor_map_hom {Y Y' : SymmetricSequence.{0}} (g : Y ⟶ Y') :
    ((freeModuleFunctor 𝕊).map g).hom = 𝕊 ◁ g := rfl

lemma freeRtModIso_inv_hom (Y Z : SymmetricSequence.{0}) :
    (freeRtModIso 𝕊 Y Z).inv.hom = (α_ 𝕊 Y Z).inv := rfl

lemma ev_freeSmashIso_inv (m : ℕ) (B K : PointedSSet.{0}) :
    (evSpectrum m).map (freeSmashIso m B K).inv =
      (𝕊 ◁ (freeTensorIso m 0 B K).inv).natTrans.app (𝔪 m) ≫
        (α_ 𝕊 ((seqFree m).obj B) ((seqFree 0).obj K)).inv.natTrans.app (𝔪 m) ≫
          (relFreeIso 𝕊 ((freeSpectrum m).obj B) ((seqFree 0).obj K)).inv.hom.natTrans.app (𝔪 m) := by
  exact eq_of_heq_sides (ev_inv_trans m _ _ _) rfl rfl HEq.rfl
    (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))

/-- **The generator formula**: `[b ∧ k] ∈ F_m(B ∧ K)_m` corresponds, under
`F_mB ∧_𝕊 F₀K ≅ F_m(B ∧ K)` and `(F_mB ∧_𝕊 F₀K)_m ≅ (F_mB)_m ∧ K`, to `[b] ∧ k`. -/
theorem unit_freeSmashIso_inv_levIso (m : ℕ) (B K : PointedSSet.{0}) :
    (freeSpectrumAdj m).unit.app (B ⊗ K) ≫ (evSpectrum m).map (freeSmashIso m B K).inv ≫
      (levIso m ((freeSpectrum m).obj B) K).hom = (freeSpectrumAdj m).unit.app B ▷ K := by
  rw [freeSpectrumAdj_unit_app, freeSpectrumAdj_unit_app, levIso_hom, ev_freeSmashIso_inv]
  exact eq_of_heq_sides (unit_gen_expanded m B K) rfl rfl
    (heq_comp rfl rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
      (heq_comp rfl rfl rfl
        (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))
        (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl
          (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)))))
    (heq_whiskerRight rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))

end VEnr

end StableAdams.SectionedFibrationClassification.SymSp
