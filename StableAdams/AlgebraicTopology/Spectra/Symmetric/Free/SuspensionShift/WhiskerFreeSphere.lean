module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Generator
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFreeGenerators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Adjunction
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.SmashGenerators
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ingredients for `λ_n ∧ F_aS⁰ ≅ λ_{n+a}`: casts, generator formulas, module-level whiskering

* `castFree`, `homEquiv_castFree`: index casts of free spectra and their adjuncts;
* `gen_gU_sm_gen`, `tensor_act_gen'`, `act_free`: the free action on the unit inclusion in every degree;
* `fgen_comp_eq`, **`lam_gen`**: `λ_n` on its generator is the structure coordinate `[c, gen_n]`
  transported along `ordCast n`;
* `FBVP` (value-preserving bijections) and **`ordCast_index`**:
  `α⁻¹ ≫ ordCast n ▷ a = ordCast (n + a) ≫ (cast (n+1)+a ↔ (n+a)+1)`;
* `freeRel_whisker`, **`lam_whisker_step1`**: at module level,
  `λ_n ▷ F_aS⁰` followed by `F_nS⁰ ∧ F_aS⁰ ≅ 𝕊⊙(X'⊙Y)` is the comparison for `F_{n+1}C ∧ F_aS⁰`
  followed by the free-module map induced by `λ_n ⊙ Y` (via `relFreeHom_natural`).
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere
private lemma eq_of_heq_eq_heq.{u} {α β : Sort u} {a d : α} {b c : β} (hbc : b = c) (hab : HEq a b)
    (hcd : HEq c d) : a = d :=
  eq_of_heq (hab.trans ((heq_of_eq hbc).trans hcd))

private lemma heq_comp.{v, u} {C : Type u} [Category.{v} C] {X Y Z X' Y' Z' : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private lemma heq_id.{v, u} {C : Type u} [Category.{v} C] {X X' : C} (hX : X = X') :
    HEq (𝟙 X) (𝟙 X') := by
  subst hX
  rfl

private lemma heq_app.{v₁, v₂, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F G F' G' : C ⥤ D} (hF : F = F') (hG : G = G') {τ : F ⟶ G} {τ' : F' ⟶ G'}
    (hτ : HEq τ τ') {a a' : C} (ha : a = a') : HEq (τ.app a) (τ'.app a') := by
  subst hF hG ha
  obtain rfl := eq_of_heq hτ
  rfl

private lemma heq_map.{v₁, v₂, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F F' : C ⥤ D} (hF : F = F') {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : HEq f f') : HEq (F.map f) (F'.map f') := by
  subst hF hX hY
  obtain rfl := eq_of_heq hf
  rfl

private lemma heq_tensorHom.{v, u} {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' : V} (h₁ : X₁ = X₁') (h₂ : Y₁ = Y₁') (h₃ : X₂ = X₂')
    (h₄ : Y₂ = Y₂') {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {f' : X₁' ⟶ Y₁'} {g' : X₂' ⟶ Y₂'} (hf : HEq f f')
    (hg : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst h₁ h₂ h₃ h₄
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private lemma heq_whiskerRight.{v, u} {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y X' Y' : V} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : HEq f f')
    (Z : V) : HEq (f ▷ Z) (f' ▷ Z) := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  rfl

private lemma gen_sm_gen_aux.{v₁, v₂, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {V : Type u₂}
    [Category.{v₂} V] [MonoidalCategory C] [MonoidalCategory V]
    [∀ (F G : C ⥤ V), (tensor C).HasPointwiseLeftKanExtension (F ⊠ G)]
    [(Functor.fromPUnit.{0} <| 𝟙_ C).HasPointwiseLeftKanExtension
      (Functor.fromPUnit.{0} <| 𝟙_ V)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorRight v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((𝟭 C).prod <| Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((tensor C).prod (𝟭 C)) d) (tensorRight v)]
    (F G G' : C ⊛⥤ V) (g : G ⟶ G') (M : F ⊗ G' ⟶ F ⊗ G) (hM : F ◁ g ≫ M = 𝟙 _) (x y : C) {K : V}
    (ι : K ⟶ G.functor.obj y) :
    F.functor.obj x ◁ (ι ≫ g.natTrans.app y) ≫ (DayFunctor.η F G').app (x, y) ≫
        M.natTrans.app (x ⊗ y) =
      F.functor.obj x ◁ ι ≫ (DayFunctor.η F G).app (x, y) := by
  have e := congrArg (fun φ => φ.natTrans.app (x ⊗ y)) hM
  rw [MonoidalCategory.whiskerLeft_comp_assoc,
    ← DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc,
    ← NatTrans.comp_app, ← DayFunctor.comp_natTrans, e]
  exact congrArg _ (Category.comp_id _)

private lemma lam_gen_aux.{v, u} {C : Type u} [Category.{v} C] {A B D D' E F G : C} (r : A ⟶ B)
    (tu : B ⟶ D) (η : D ⟶ E) (s : E ⟶ F) (m : F ⟶ G) (tw : B ⟶ D') (k : D' ⟶ F)
    (h : tu ≫ η ≫ s = tw ≫ k) : r ≫ tu ≫ (η ≫ s) ≫ m = (r ≫ tw) ≫ k ≫ m := by
  simp only [Category.assoc]
  rw [reassoc_of% h]

/-- Index cast of free spectra. -/
noncomputable def castFree {k k' : ℕ} (h : k = k') (B : PointedSSet.{0}) :
    (freeSpectrum k).obj B ≅ (freeSpectrum k').obj B :=
  eqToIso (by rw [h])

/-- Adjuncts along an index cast. -/
lemma homEquiv_castFree {k k' : ℕ} (h : k = k') (B : PointedSSet.{0}) {E : SymmetricSpectrum}
    (φ : (freeSpectrum k').obj B ⟶ E) :
    (freeSpectrumAdj k).homEquiv _ _ ((castFree h B).hom ≫ φ) =
      (freeSpectrumAdj k').homEquiv _ _ φ ≫
        E.X.functor.map (FiniteBijection.isoMk (finCongr (congrArg id h.symm))).hom := by
  subst h
  have e : (FiniteBijection.isoMk (finCongr (congrArg id (rfl : k = k)))).hom = 𝟙 (𝔪 k) :=
    FiniteBijection.hom_ext fun _ => rfl
  rw [e, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  simp [castFree]

/-- The free action on the unit inclusion recovers the generator, in every degree. -/
lemma gen_gU_sm_gen (x y : FiniteBijection) (Y : SymmetricSequence.{0}) {K : PointedSSet.{0}}
    (ι : K ⟶ Y.functor.obj y) :
    SymmetricSequence.sphere.functor.obj x ◁ (ι ≫ (gU Y).natTrans.app y) ≫
        (DayFunctor.η 𝕊 (𝕊 ⊗ Y)).app (x, y) ≫
        ((α_ 𝕊 𝕊 Y).inv ≫ (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊) ▷ Y).natTrans.app (x ⊗ y) =
      SymmetricSequence.sphere.functor.obj x ◁ ι ≫ (DayFunctor.η 𝕊 Y).app (x, y) := by
  exact eq_of_heq_eq_heq
    (gen_sm_gen_aux 𝕊 Y _ (gU Y) ((α_ 𝕊 𝕊 Y).inv ≫ (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊) ▷ Y :) (gU_sm_free Y) x y ι)
    (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl (heq_app rfl rfl HEq.rfl rfl)
      (heq_app rfl rfl HEq.rfl rfl))) (heq_comp rfl rfl rfl HEq.rfl (heq_app rfl rfl HEq.rfl rfl))

lemma fgen_comp_eq (k : ℕ) (B : PointedSSet.{0}) {E : SymmetricSpectrum}
    (φ : (freeSpectrum k).obj B ⟶ E) :
    fgen k B ≫ φ.hom.natTrans.app (𝔪 k) = (freeSpectrumAdj k).homEquiv _ _ φ := by
  rw [Adjunction.homEquiv_unit]
  rfl

lemma tensor_act_gen' (x y : FiniteBijection) (Y : SymmetricSequence.{0}) {A K : PointedSSet.{0}}
    (t : A ⟶ SymmetricSequence.sphere.functor.obj x) (ι : K ⟶ Y.functor.obj y) :
    (t ⊗ₘ (ι ≫ (gU Y).natTrans.app y)) ≫ (DayFunctor.η 𝕊 (𝕊 ⊗ Y)).app (x, y) ≫
        ((α_ 𝕊 𝕊 Y).inv ≫ (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊) ▷ Y).natTrans.app (x ⊗ y) =
      t ▷ K ≫ (SymmetricSequence.sphere.functor.obj x ◁ ι ≫ MixedGen.ηd 𝕊 Y x y) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, gen_gU_sm_gen]
  rfl

@[reassoc]
lemma act_free (x : FiniteBijection) (n : ℕ) (B : PointedSSet.{0}) {A : PointedSSet.{0}}
    (t : A ⟶ SymmetricSequence.sphere.functor.obj x) :
    (t ⊗ₘ (freeSpectrumAdj n).unit.app B) ≫
        (DayFunctor.η 𝕊 ((freeSpectrum n).obj B).X).app (x, 𝔪 n) ≫
        (ModObj.smul (M := SymmetricSequence.sphere) (X := ((freeSpectrum n).obj B).X)).natTrans.app (x ⊗ 𝔪 n) =
      t ▷ B ≫ (SymmetricSequence.sphere.functor.obj x ◁ Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => B) (𝟙 _) ≫
        MixedGen.ηd 𝕊 ((seqFree n).obj B) x (𝔪 n)) := by
  rw [freeSpectrumAdj_unit_app]
  exact eq_of_heq_eq_heq
    (tensor_act_gen' x (𝔪 n) ((seqFree n).obj B) t (Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => B) (𝟙 _)))
    (heq_comp rfl rfl rfl (heq_tensorHom rfl rfl rfl rfl HEq.rfl
        (heq_comp rfl rfl rfl HEq.rfl (heq_app rfl rfl HEq.rfl rfl)))
      (heq_comp rfl rfl rfl (heq_app rfl rfl HEq.rfl rfl) (heq_app rfl rfl HEq.rfl rfl)))
    HEq.rfl

/-- **`λ_n` on its generator**: the structure coordinate `[c, gen_n]`. -/
lemma lam_gen (n : ℕ) :
    fgen (n + 1) PointedSSet.circle ≫ (lam n).hom.natTrans.app (𝔪 (n + 1)) =
      ((ρ_ PointedSSet.circle).inv ≫ toSmashPowOne PointedSSet.circle ▷ 𝟙_ PointedSSet.{0}) ≫
        (SymmetricSequence.sphere.functor.obj (𝔪 1) ◁
            Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
          MixedGen.ηd 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0})) (𝔪 1) (𝔪 n)) ≫
        (𝕊 ⊗ (seqFree n).obj (𝟙_ PointedSSet.{0})).functor.map (ordCast n) := by
  rw [fgen_comp_eq, lam, Equiv.apply_symm_apply, structCoord, seqStructure, actionAt]
  exact eq_of_heq_eq_heq
    (lam_gen_aux _ _ _ _ _ _ _
      (act_free (𝔪 1) n (𝟙_ PointedSSet.{0}) (toSmashPowOne PointedSSet.circle)))
    (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl
      (heq_tensorHom rfl rfl rfl rfl HEq.rfl HEq.rfl)
      (heq_comp rfl rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl) HEq.rfl)))
    (heq_comp rfl rfl rfl (heq_comp rfl rfl rfl HEq.rfl (heq_whiskerRight rfl rfl HEq.rfl _))
      (heq_comp rfl rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
        (heq_map rfl rfl rfl HEq.rfl)))

/-- A morphism of `FiniteBijection` fixing the value of every index. -/
def FBVP {u v : FiniteBijection} (f : u ⟶ v) : Prop := ∀ i, (f.toEquiv i).val = i.val

lemma FBVP.comp {u v t : FiniteBijection} {f : u ⟶ v} {g : v ⟶ t} (hf : FBVP f) (hg : FBVP g) :
    FBVP (f ≫ g) := fun i => (hg _).trans (hf i)

lemma FBVP.whiskerRight {u v : FiniteBijection} {f : u ⟶ v} (hf : FBVP f) (m : FiniteBijection) :
    FBVP (f ▷ m) := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [FiniteBijection.toEquiv_whiskerRight_castAdd]
    simpa using hf i
  | right i =>
    rw [FiniteBijection.toEquiv_whiskerRight_natAdd]
    simp only [Fin.natAdd, Fin.val_mk]
    have := FiniteBijection.eq_of_hom f
    subst this
    rfl

lemma FBVP.isoMk_finCongr {u v : FiniteBijection} (h : u.len = v.len) :
    FBVP (FiniteBijection.isoMk (finCongr h)).hom := fun _ => rfl

lemma FBVP.eq {u v : FiniteBijection} {f g : u ⟶ v} (hf : FBVP f) (hg : FBVP g) : f = g :=
  FiniteBijection.hom_ext fun i => Fin.ext ((hf i).trans (hg i).symm)

lemma ordCast_index (n a : ℕ) (h : n + 1 + a = n + a + 1) :
    (α_ (𝔪 1) (𝔪 n) (𝔪 a)).inv ≫ ordCast n ▷ 𝔪 a =
      ordCast (n + a) ≫ (FiniteBijection.isoMk (finCongr (congrArg id h.symm))).hom :=
  FBVP.eq (FBVP.comp (f := (α_ (𝔪 1) (𝔪 n) (𝔪 a)).inv) (fun _ => rfl)
      (FBVP.whiskerRight (f := ordCast n) (fun _ => rfl) _))
    (FBVP.comp (f := ordCast (n + a)) (fun _ => rfl) (FBVP.isoMk_finCongr _))

section gen
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A module map between free modules, smashed with a free module, through the comparison. -/
theorem freeRel_whisker {X X' : C} (g : freeModule R X ⟶ freeModule R X') (Y : C) :
    (g ⊗ₘ (freeModuleFunctor R).map (𝟙 Y)) ≫ (relFreeIso R (freeModule R X') Y ≪≫
        freeRtModIso R X' Y).hom =
      (relFreeIso R (freeModule R X) Y ≪≫ freeRtModIso R X Y).hom ≫
        ((freeRtModIso R X Y).inv ≫ rtModMap R g (𝟙 Y) ≫ (freeRtModIso R X' Y).hom) := by
  have hn := relFreeHom_natural R g (𝟙 Y)
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
  have h2 := congrArg (· ≫ (freeRtModIso R X' Y).hom) hn
  exact ((Category.assoc _ _ _).symm.trans h2).trans (Category.assoc _ _ _)

end gen

/-- **Step 1 for `λ_n ∧ F_aS⁰`**, at module level. -/
theorem lam_whisker_step1 (n a : ℕ) :
    lam n ▷ (freeSpectrum a).obj (𝟙_ PointedSSet.{0}) ≫
        (relFreeIso SymmetricSequence.sphere ((freeSpectrum n).obj (𝟙_ PointedSSet.{0}))
          ((seqFree a).obj (𝟙_ PointedSSet.{0})) ≪≫ freeRtModIso SymmetricSequence.sphere
            ((seqFree n).obj (𝟙_ PointedSSet.{0})) ((seqFree a).obj (𝟙_ PointedSSet.{0}))).hom =
      (relFreeIso SymmetricSequence.sphere ((freeSpectrum (n + 1)).obj PointedSSet.circle)
          ((seqFree a).obj (𝟙_ PointedSSet.{0})) ≪≫ freeRtModIso SymmetricSequence.sphere
            ((seqFree (n + 1)).obj PointedSSet.circle) ((seqFree a).obj (𝟙_ PointedSSet.{0}))).hom ≫
        ((freeRtModIso SymmetricSequence.sphere ((seqFree (n + 1)).obj PointedSSet.circle)
            ((seqFree a).obj (𝟙_ PointedSSet.{0}))).inv ≫
          rtModMap SymmetricSequence.sphere (lam n) (𝟙 _) ≫
          (freeRtModIso SymmetricSequence.sphere ((seqFree n).obj (𝟙_ PointedSSet.{0}))
            ((seqFree a).obj (𝟙_ PointedSSet.{0}))).hom) := by
  have h := freeRel_whisker SymmetricSequence.sphere (lam n) ((seqFree a).obj (𝟙_ PointedSSet.{0}))
  rw [CategoryTheory.Functor.map_id] at h
  rw [← tensorHom_id]
  exact eq_of_heq_eq_heq h
    (heq_comp rfl rfl rfl (heq_tensorHom
      (X₁' := freeModule 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle))
      (Y₁' := freeModule 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0}))) rfl rfl rfl rfl HEq.rfl (heq_id rfl))
      HEq.rfl)
    (heq_comp rfl rfl rfl HEq.rfl
      (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)))

/-- The free unit is natural. -/
@[reassoc]
lemma fU_natural {Y Z : SymmetricSequence.{0}} (φ : Y ⟶ Z) :
    GenFree.fU 𝕊 Y ≫ 𝕊 ◁ φ = φ ≫ GenFree.fU 𝕊 Z := by
  simp only [GenFree.fU, Category.assoc]
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]

end StableAdams.ConnectiveComplexKTheory.SymStab
