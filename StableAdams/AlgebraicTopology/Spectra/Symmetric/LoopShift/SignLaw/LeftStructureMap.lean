module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Braiding
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.TransitionLevel
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Associator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.WhiskerFreeSphere
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.LeftStructureMapGenerator
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `σ1` is the retained structure map

The left structure map `σ1 Z m : C ∧ Z_m ⟶ Z_{1+m}` of the `cotLevelIso` coordinates is computed
at the level of symmetric sequences, avoiding component-level relative-smash composites:

* `fUc_spec`, `freeRel_ext_spec`: `fU_comp_hom` and `freeRel_hom_ext` in the monoidal structure
  of `SymmetricSpectrum`; `ffi_fU`: `freeFreeIso` on the free units is `freeTensorIso ≫ fU`;
* `rhs_seq`: `(λ₀' ▷ F_m Z_m) ≫ λ ≫ ε` on the free units is `(fU ≫ λ₀') ⊗ (fU ≫ ε) ≫ sm` (SigmaStruct
  `whR_spec`, `lu_spec`; the counit is a module map);
* `seq_val`: both sides on the generator pair (`freeTensorCorep`, SigmaStruct `lam0_adj`, the counit);
* `sig_H`: `freeFreeIso ≫ PsiS = (λ₀' ▷ F_m Z_m) ≫ λ ≫ ε` for the adjunct `PsiS` of `(t1 ▷ Z_m) ≫ actionAt`;
* **`sigma1_eq`**: `σ1 Z m = (t1 ▷ Z_m) ≫ actionAt Z 1 m`;
* **`sigma1_circ`**: `σ1 Z m ≫ Z(ordCast m) = circStruct Z m`, the circle structure map of
  `forgetSeq Z` (Topology `seqStructure`, `circStruct`, `adjStruct`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SigmaSeq

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel StableAdams.ConnectiveComplexKTheory.SymStab.SigmaStruct
open RelSmash ModLim
open scoped DayFunctor

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle
local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- `fU_comp_hom`, stated in the monoidal structure of `SymmetricSpectrum`. -/
lemma fUc_spec (X Y : SymmetricSequence.{0}) :
    (GenFree.fU 𝕊 X ⊗ₘ GenFree.fU 𝕊 Y) ≫ relπ 𝕊 (freeModule 𝕊 X : SymmetricSpectrum) (freeModule 𝕊 Y) ≫
        (FreeBraidSp.GenFree.cmpF 𝕊 X Y).hom.hom = GenFree.fU 𝕊 (X ⊗ Y) :=
  FreeBraidSp.GenFree.fU_comp_hom 𝕊 X Y

/-- `freeRel_hom_ext`, stated in the monoidal structure of `SymmetricSpectrum`. -/
lemma freeRel_ext_spec (X Y : SymmetricSequence.{0}) {M : SymmetricSpectrum}
    (f g : (freeModule 𝕊 X : SymmetricSpectrum) ⊗ (freeModule 𝕊 Y : SymmetricSpectrum) ⟶ M)
    (h : (GenFree.fU 𝕊 X ⊗ₘ GenFree.fU 𝕊 Y) ≫ relπ 𝕊 (freeModule 𝕊 X : SymmetricSpectrum) (freeModule 𝕊 Y) ≫ f.hom =
      (GenFree.fU 𝕊 X ⊗ₘ GenFree.fU 𝕊 Y) ≫ relπ 𝕊 (freeModule 𝕊 X : SymmetricSpectrum) (freeModule 𝕊 Y) ≫ g.hom) :
    f = g :=
  GenFree.freeRel_hom_ext 𝕊 X Y f g h

private lemma assoc4 {D : Type*} [Category D] {A B X Y Z : D} (f : A ⟶ B) (p : B ⟶ X) (c : X ⟶ Y)
    (w : Y ⟶ Z) : f ≫ p ≫ (c ≫ w) = (f ≫ p ≫ c) ≫ w :=
  (congrArg (f ≫ ·) (Category.assoc p c w).symm).trans (Category.assoc f (p ≫ c) w).symm

/-- The free-module map of `freeFreeIso` on the free units. -/
lemma ffi_fU (a b : ℕ) (B K : PointedSSet.{0}) :
    (GenFree.fU 𝕊 ((seqFree a).obj B) ⊗ₘ GenFree.fU 𝕊 ((seqFree b).obj K)) ≫
        relπ 𝕊 ((freeSpectrum a).obj B) ((freeSpectrum b).obj K) ≫ (freeFreeIso a b B K).hom.hom =
      (freeTensorIso a b B K).hom ≫ GenFree.fU 𝕊 ((seqFree (a + b)).obj (B ⊗ K)) := by
  have e : (freeFreeIso a b B K).hom.hom =
      (FreeBraidSp.GenFree.cmpF 𝕊 ((seqFree a).obj B) ((seqFree b).obj K)).hom.hom ≫
        (𝕊 ◁ (freeTensorIso a b B K).hom) :=
    congrArg Mod.Hom.hom (FreeAssocFF.ffi_hom a b B K)
  have h1 := fUc_spec ((seqFree a).obj B) ((seqFree b).obj K)
  have h2 := FreeBraidSp.GenFree.fU_nat 𝕊 (freeTensorIso a b B K).hom
  have s1 : (GenFree.fU 𝕊 ((seqFree a).obj B) ⊗ₘ GenFree.fU 𝕊 ((seqFree b).obj K)) ≫
        relπ 𝕊 ((freeSpectrum a).obj B) ((freeSpectrum b).obj K) ≫ (freeFreeIso a b B K).hom.hom =
      (GenFree.fU 𝕊 ((seqFree a).obj B) ⊗ₘ GenFree.fU 𝕊 ((seqFree b).obj K)) ≫
        relπ 𝕊 ((freeSpectrum a).obj B) ((freeSpectrum b).obj K) ≫
          ((FreeBraidSp.GenFree.cmpF 𝕊 ((seqFree a).obj B) ((seqFree b).obj K)).hom.hom ≫
            (𝕊 ◁ (freeTensorIso a b B K).hom)) := congrArg (fun t => _ ≫ _ ≫ t) e
  have s2 : (GenFree.fU 𝕊 ((seqFree a).obj B) ⊗ₘ GenFree.fU 𝕊 ((seqFree b).obj K)) ≫
        relπ 𝕊 ((freeSpectrum a).obj B) ((freeSpectrum b).obj K) ≫
          ((FreeBraidSp.GenFree.cmpF 𝕊 ((seqFree a).obj B) ((seqFree b).obj K)).hom.hom ≫
            (𝕊 ◁ (freeTensorIso a b B K).hom)) =
      ((GenFree.fU 𝕊 ((seqFree a).obj B) ⊗ₘ GenFree.fU 𝕊 ((seqFree b).obj K)) ≫
        relπ 𝕊 ((freeSpectrum a).obj B) ((freeSpectrum b).obj K) ≫
          (FreeBraidSp.GenFree.cmpF 𝕊 ((seqFree a).obj B) ((seqFree b).obj K)).hom.hom) ≫
            (𝕊 ◁ (freeTensorIso a b B K).hom) := assoc4 _ _ _ _
  have s3 := congrArg (· ≫ (𝕊 ◁ (freeTensorIso a b B K).hom)) h1
  exact s1.trans (s2.trans (s3.trans h2))

/-- Generic: `(a ⊗ b) ≫ (f ▷ Y) ≫ (X' ◁ g) = (a ≫ f) ⊗ (b ≫ g)`. -/
lemma tens_whisk {D : Type*} [Category D] [MonoidalCategory D] {A B X Y X' Y' : D} (a : A ⟶ X) (b : B ⟶ Y)
    (f : X ⟶ X') (g : Y ⟶ Y') : (a ⊗ₘ b) ≫ (f ▷ Y) ≫ (X' ◁ g) = (a ≫ f) ⊗ₘ (b ≫ g) := by
  rw [← MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_comp_tensorHom]

lemma whR_r {E E' : SymmetricSpectrum} (f : E ⟶ E') (D : SymmetricSpectrum) {T : SymmetricSequence.{0}}
    (r : (E' ⊗ D).X ⟶ T) :
    relπ 𝕊 E D ≫ (f ▷ D).hom ≫ r = (f.hom ▷ D.X) ≫ relπ 𝕊 E' D ≫ r := by
  rw [← Category.assoc, whR_spec, Category.assoc]

lemma lu_r (M : SymmetricSpectrum) {T : SymmetricSequence.{0}} (r : M.X ⟶ T) :
    relπ 𝕊 (𝟙_ SymmetricSpectrum) M ≫ (λ_ M).hom.hom ≫ r = sm 𝕊 M.X ≫ r :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (lu_spec M))

lemma counit_sm (m : ℕ) (Z : SymmetricSpectrum) :
    sm 𝕊 ((freeSpectrum m).obj ((evSpectrum m).obj Z)).X ≫ ((freeSpectrumAdj m).counit.app Z).hom =
      (𝕊 ◁ ((freeSpectrumAdj m).counit.app Z).hom) ≫ sm 𝕊 Z.X :=
  ((freeSpectrumAdj m).counit.app Z).isModHom.smul_hom

/-- **The defining map of `σ1` on the free units.** -/
lemma rhs_seq (m : ℕ) (Z : SymmetricSpectrum) :
    (GenFree.fU 𝕊 ((seqFree 1).obj C) ⊗ₘ GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z))) ≫
        relπ 𝕊 F1C ((freeSpectrum m).obj ((evSpectrum m).obj Z)) ≫
          ((lam0' ▷ (freeSpectrum m).obj ((evSpectrum m).obj Z)) ≫ (λ_ _).hom ≫
            (freeSpectrumAdj m).counit.app Z).hom =
      ((GenFree.fU 𝕊 ((seqFree 1).obj C) ≫ lam0'.hom) ⊗ₘ
          (GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z)) ≫ ((freeSpectrumAdj m).counit.app Z).hom)) ≫
        sm 𝕊 Z.X := by
  have c1 := whR_r lam0' ((freeSpectrum m).obj ((evSpectrum m).obj Z))
    ((λ_ ((freeSpectrum m).obj ((evSpectrum m).obj Z))).hom.hom ≫ ((freeSpectrumAdj m).counit.app Z).hom)
  have c2 := lu_r ((freeSpectrum m).obj ((evSpectrum m).obj Z)) ((freeSpectrumAdj m).counit.app Z).hom
  have c3 := counit_sm m Z
  have c4 := tens_whisk (GenFree.fU 𝕊 ((seqFree 1).obj C))
    (GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z))) lam0'.hom ((freeSpectrumAdj m).counit.app Z).hom
  have e0 : ((lam0' ▷ (freeSpectrum m).obj ((evSpectrum m).obj Z)) ≫ (λ_ _).hom ≫
      (freeSpectrumAdj m).counit.app Z).hom =
      (lam0' ▷ (freeSpectrum m).obj ((evSpectrum m).obj Z)).hom ≫
        (λ_ ((freeSpectrum m).obj ((evSpectrum m).obj Z))).hom.hom ≫ ((freeSpectrumAdj m).counit.app Z).hom := rfl
  exact (congrArg (fun t => _ ≫ _ ≫ t) e0).trans ((congrArg (_ ≫ ·) c1).trans
    ((congrArg (fun t => _ ≫ _ ≫ t) c2).trans ((congrArg (fun t => _ ≫ _ ≫ t) c3).trans
      ((assoc4 _ _ _ _).trans (congrArg (· ≫ sm 𝕊 Z.X) c4)))))

/-- Components of a composite of symmetric sequences (variable morphisms). -/
lemma comp_split {X Y W : SymmetricSequence.{0}} (f : X ⟶ Y) (g : Y ⟶ W) (x : FiniteBijection) :
    (f ≫ g).natTrans.app x = f.natTrans.app x ≫ g.natTrans.app x := rfl

/-- The target of `σ1`, as a map of free spectra. -/
def PsiS (m : ℕ) (Z : SymmetricSpectrum) :
    (freeSpectrum (1 + m)).obj (C ⊗ (evSpectrum m).obj Z) ⟶ Z :=
  ((freeSpectrumAdj (1 + m)).homEquiv _ Z).symm ((toSmashPowOne C ▷ _) ≫ actionAt Z 1 m)

lemma fgen_hom {k : ℕ} {B : PointedSSet.{0}} {E : SymmetricSpectrum} (φ : (freeSpectrum k).obj B ⟶ E) :
    FreeBraid.gen k B ≫ (GenFree.fU 𝕊 ((seqFree k).obj B) ≫ φ.hom).natTrans.app (𝔪 k) =
      (freeSpectrumAdj k).homEquiv _ _ φ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom.natTrans.app (𝔪 k)) (fgen_eq k B).symm).trans
    (fgen_comp_eq k B φ))

private lemma fgen_hom_of {k : ℕ} {B : PointedSSet.{0}} {E : SymmetricSpectrum}
    (φ : (freeSpectrum k).obj B ⟶ E) (ψ : 𝕊 ⊗ (seqFree k).obj B ⟶ E.X) (hψ : ψ = φ.hom)
    {t : B ⟶ (evSpectrum k).obj E} (ht : (freeSpectrumAdj k).homEquiv _ _ φ = t) :
    FreeBraid.gen k B ≫ (GenFree.fU 𝕊 ((seqFree k).obj B) ≫ ψ).natTrans.app (𝔪 k) = t := by
  subst hψ
  exact (fgen_hom φ).trans ht

private lemma homEquiv_cast {n n' : ℕ} {X : PointedSSet.{0}} {Y Y' : SymmetricSpectrum}
    {f : (freeSpectrum n).obj X ⟶ Y} {f' : (freeSpectrum n').obj X ⟶ Y'}
    {t : X ⟶ (evSpectrum n).obj Y} {t' : X ⟶ (evSpectrum n').obj Y'}
    (H : (freeSpectrumAdj n').homEquiv _ _ f' = t') (hn : n = n') (hY : Y = Y') (hf : HEq f f')
    (ht : HEq t t') : (freeSpectrumAdj n).homEquiv _ _ f = t := by
  subst hn hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq ht
  exact H

private lemma homEquiv_counit_id {P Q : Type*} [Category P] [Category Q] {F : P ⥤ Q} {G : Q ⥤ P}
    (adj : F ⊣ G) (Y : Q) : adj.homEquiv (G.obj Y) ((𝟭 Q).obj Y) (adj.counit.app Y) = 𝟙 (G.obj Y) := by
  rw [Adjunction.homEquiv_unit]
  exact adj.right_triangle_components Y

lemma adj_one : freeSpectrumAdj 1 = freeSpectrumAdj (0 + 1) := rfl

lemma lam0_adj0 : (freeSpectrumAdj (0 + 1)).homEquiv _ _ lam0' = toSmashPowOne C :=
  homEquiv_cast lam0_adj rfl rfl HEq.rfl HEq.rfl

/-- `λ₀'` on its generator, at index `1`. -/
lemma lam0_adj1 : (freeSpectrumAdj 1).homEquiv _ _ lam0' = toSmashPowOne C :=
  homEquiv_cast lam0_adj0 rfl rfl HEq.rfl HEq.rfl

lemma lam0_one : FreeBraid.gen 1 C ≫ (GenFree.fU 𝕊 ((seqFree 1).obj C) ≫ lam0'.hom).natTrans.app (𝔪 1) =
    toSmashPowOne C :=
  fgen_hom_of lam0' lam0'.hom rfl lam0_adj1

lemma counit_one (m : ℕ) (Z : SymmetricSpectrum) :
    FreeBraid.gen m ((evSpectrum m).obj Z) ≫ (GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z)) ≫
      ((freeSpectrumAdj m).counit.app Z).hom).natTrans.app (𝔪 m) = 𝟙 _ :=
  fgen_hom_of ((freeSpectrumAdj m).counit.app Z) ((freeSpectrumAdj m).counit.app Z).hom rfl
    (homEquiv_counit_id (freeSpectrumAdj m) Z)

private lemma app_heq {J D : Type*} [Category J] [Category D] {F G : J ⥤ D} (α : F ⟶ G) {x x' : J}
    (hx : x = x') : HEq (α.app x) (α.app x') := by
  subst hx
  rfl

private lemma apply_of_eq_symm {α β : Sort*} (e : α ≃ β) {a : α} {b : β} (h : a = e.symm b) :
    e a = b := by
  subst h
  exact e.apply_symm_apply b

private lemma tensor_app {X X' Y Y' W : FiniteBijection ⊛⥤ PointedSSet.{0}} (p : X ⟶ X') (q : Y ⟶ Y')
    (s : X' ⊗ Y' ⟶ W) (x : FiniteBijection) : ((p ⊗ₘ q) ≫ s).natTrans.app x =
      (p ▷ Y).natTrans.app x ≫ (X' ◁ q).natTrans.app x ≫ s.natTrans.app x := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  rfl

private lemma tensor_id_heq {D : Type*} [Category D] [MonoidalCategory D] {A X' X'' B B' B'' : D}
    {u : A ⟶ X'} {v : B ⟶ B'} {t : A ⟶ X''} (hu : HEq u t) (hv : HEq v (𝟙 B))
    (hX : X' = X'') (hB' : B' = B) (hB'' : B'' = B) : HEq (u ⊗ₘ v) (t ▷ B'') := by
  subst hX hB' hB''
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hv
  exact heq_of_eq (tensorHom_id _ _)

private lemma seq_left {D : Type*} [Category D]
    {K T KG TG O1 O2 K2 U1 U2 U3 K3 V1 V2 Q1 Q2 Q3 K5 T5 : D}
    {M N : K ⟶ T} {g₂ : K2 ⟶ U1} {e₂ : U1 ⟶ U2} {f₂ : U2 ⟶ U3} {γ : K2 ⟶ U3}
    {γ₃ : K3 ⟶ V1} {p₃ : V1 ⟶ V2} {h : K3 ⟶ V2}
    {Φ₁ : Q1 ⟶ Q3} {f : Q1 ⟶ Q2} {p : Q2 ⟶ Q3} {h₄ n₄ : K5 ⟶ T5}
    {g : KG ⟶ O1} {e : O1 ⟶ O2} {Φ : O2 ⟶ TG}
    (e2 : g₂ ≫ e₂ ≫ f₂ = γ) (e3 : γ₃ ≫ p₃ = h) (e1 : Φ₁ = f ≫ p) (e4 : h₄ = n₄)
    (hp : HEq p p₃) (hM : HEq M (g ≫ e ≫ Φ)) (hN : HEq N n₄)
    (o1 : K = KG) (o2 : T = TG) (o3 : KG = K2) (o4 : O1 = U1) (o5 : O2 = U2) (o6 : O2 = Q1)
    (o7 : Q2 = U3) (o8 : TG = Q3) (o9 : K2 = K3) (o10 : U3 = V1) (o11 : Q3 = V2) (o12 : K3 = K5)
    (o13 : V2 = T5)
    (hg : HEq g g₂) (he : HEq e e₂) (hΦ : HEq Φ Φ₁) (hf : HEq f f₂) (hγ : HEq γ γ₃)
    (hh : HEq h h₄) : M = N := by
  subst o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hΦ
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hγ
  obtain rfl := eq_of_heq hh
  rw [eq_of_heq hM, eq_of_heq hN, ← e4, ← e3, ← e2, e1]
  simp only [Category.assoc]

private lemma seq_chain {D : Type*} [Category D]
    {K T KG TG K4 O1 O2 A1 A2 P2 P3 P4 PT M1 M2 M3 C1 C2 E3 N1 N2 N3 R0 R1 R2 : D}
    {M N : K ⟶ T} {g₄ : K4 ⟶ M1} {a' : M1 ⟶ M2} {b' : M2 ⟶ M3} {τ : K4 ⟶ M3}
    {e₃ : C1 ⟶ C2} {b₃ : C2 ⟶ P4} {x₃ : C1 ⟶ P4}
    {e₂ : A1 ⟶ A2} {a₂ : A2 ⟶ P3} {x₂ : A1 ⟶ P3}
    {Φ₁ : P2 ⟶ PT} {a : P2 ⟶ P3} {b : P3 ⟶ P4} {s : P4 ⟶ PT}
    {act : N1 ⟶ N3} {e₇ : N1 ⟶ N2} {s₇ : N2 ⟶ N3}
    {tw : R0 ⟶ R1} {act' : R1 ⟶ R2} {g : KG ⟶ O1} {e : O1 ⟶ O2} {Φ : O2 ⟶ TG}
    {e' : M2 ⟶ C2} {e'' : M3 ⟶ E3}
    (r4 : g₄ ≫ a' ≫ b' = τ) (r3 : e₃ ≫ b₃ = x₃) (r2 : e₂ ≫ a₂ = x₂) (hΦ : Φ₁ = a ≫ b ≫ s)
    (hact : act = e₇ ≫ s₇) (hM : HEq M (tw ≫ act')) (hτ : HEq τ tw) (hact' : HEq act' act)
    (hN : HEq N (g ≫ e ≫ Φ)) (hx₂ : HEq x₂ (a' ≫ e')) (hx₃ : HEq x₃ (b' ≫ e''))
    (o1 : O1 = A1) (o2 : O1 = M1) (o3 : O2 = A2) (o4 : O2 = P2) (o5 : P3 = C2) (o6 : M2 = C1)
    (o7 : P4 = E3) (o8 : P4 = N2) (o9 : M3 = N1) (o10 : TG = PT) (o11 : TG = N3) (o12 : KG = R0)
    (o13 : M3 = R1) (o14 : R2 = N3) (o15 : K = KG) (o16 : T = TG) (o17 : KG = K4)
    (hg : HEq g g₄) (he : HEq e e₂) (hΦ' : HEq Φ Φ₁) (ha : HEq a a₂) (hb : HEq b b₃)
    (he' : HEq e' e₃) (he'' : HEq e'' e₇) (hs : HEq s s₇) : M = N := by
  subst o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hΦ'
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq he'
  obtain rfl := eq_of_heq he''
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hτ
  obtain rfl := eq_of_heq hact'
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hx₂
  obtain rfl := eq_of_heq hx₃
  subst hΦ hact r4
  simp only [Category.assoc]
  rw [← Category.assoc e a, r2, Category.assoc, ← Category.assoc e' b, r3, Category.assoc]

/-- **The sequence-level identity behind `σ1`.** -/
lemma seq_val (m : ℕ) (Z : SymmetricSpectrum) :
    (freeTensorIso 1 m C ((evSpectrum m).obj Z)).hom ≫
        (GenFree.fU 𝕊 ((seqFree (1 + m)).obj (C ⊗ (evSpectrum m).obj Z)) ≫ (PsiS m Z).hom) =
      ((GenFree.fU 𝕊 ((seqFree 1).obj C) ≫ lam0'.hom) ⊗ₘ
          (GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z)) ≫ ((freeSpectrumAdj m).counit.app Z).hom)) ≫
        sm 𝕊 Z.X := by
  apply (freeTensorCorep 1 m C ((evSpectrum m).obj Z)).homEquiv.injective
  change freeTensorHomEquiv 1 m C _ _ _ = freeTensorHomEquiv 1 m C _ _ _
  rw [freeTensorHomEquiv_apply', freeTensorHomEquiv_apply']
  have e1 := comp_split (freeTensorIso 1 m C ((evSpectrum m).obj Z)).hom
    (GenFree.fU 𝕊 ((seqFree (1 + m)).obj (C ⊗ (evSpectrum m).obj Z)) ≫ (PsiS m Z).hom) (𝔪 1 ⊗ 𝔪 m)
  have e2 := FreeBraid.genPair_hom 1 m C ((evSpectrum m).obj Z)
  have e3 := fgen_hom (PsiS m Z)
  have r2 := DayFunctor.η_app_comp_whiskerRight_natTrans_app
    (GenFree.fU 𝕊 ((seqFree 1).obj C) ≫ lam0'.hom) ((seqFree m).obj ((evSpectrum m).obj Z)) (𝔪 1) (𝔪 m)
  have r3 := DayFunctor.η_app_comp_whiskerLeft_natTrans_app (𝟙_ SymmetricSpectrum).X
    (GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z)) ≫ ((freeSpectrumAdj m).counit.app Z).hom)
    (𝔪 1) (𝔪 m)
  have r4 := tens_whisk (FreeBraid.gen 1 C) (FreeBraid.gen m ((evSpectrum m).obj Z))
    ((GenFree.fU 𝕊 ((seqFree 1).obj C) ≫ lam0'.hom).natTrans.app (𝔪 1))
    ((GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z)) ≫
      ((freeSpectrumAdj m).counit.app Z).hom).natTrans.app (𝔪 m))
  apply Eq.trans
  · apply seq_left
    · exact e2
    · exact e3
    · exact e1
    · exact apply_of_eq_symm _ (PsiS.eq_1 m Z)
    · exact app_heq _ rfl
    all_goals first | exact HEq.rfl | exact rfl
  · apply seq_chain
    · exact r4
    · exact r3
    · exact r2
    · exact tensor_app (GenFree.fU 𝕊 ((seqFree 1).obj C) ≫ lam0'.hom)
        (GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z)) ≫ ((freeSpectrumAdj m).counit.app Z).hom)
        (sm 𝕊 Z.X) _
    · exact actionAt.eq_1 Z 1 m
    · exact HEq.rfl
    · exact tensor_id_heq (heq_of_eq lam0_one) (heq_of_eq (counit_one m Z)) rfl rfl rfl
    all_goals first | exact HEq.rfl | exact rfl

lemma lhs_seq (m : ℕ) (Z : SymmetricSpectrum) :
    (GenFree.fU 𝕊 ((seqFree 1).obj C) ⊗ₘ GenFree.fU 𝕊 ((seqFree m).obj ((evSpectrum m).obj Z))) ≫
        relπ 𝕊 ((freeSpectrum 1).obj C) ((freeSpectrum m).obj ((evSpectrum m).obj Z)) ≫
          ((freeFreeIso 1 m C ((evSpectrum m).obj Z)).hom ≫ PsiS m Z).hom =
      (freeTensorIso 1 m C ((evSpectrum m).obj Z)).hom ≫
        (GenFree.fU 𝕊 ((seqFree (1 + m)).obj (C ⊗ (evSpectrum m).obj Z)) ≫ (PsiS m Z).hom) := by
  have e0 : ((freeFreeIso 1 m C ((evSpectrum m).obj Z)).hom ≫ PsiS m Z).hom =
      (freeFreeIso 1 m C ((evSpectrum m).obj Z)).hom.hom ≫ (PsiS m Z).hom := rfl
  have f := ffi_fU 1 m C ((evSpectrum m).obj Z)
  exact (congrArg (fun t => _ ≫ _ ≫ t) e0).trans ((assoc4 _ _ _ _).trans
    ((congrArg (· ≫ (PsiS m Z).hom) f).trans (Category.assoc _ _ _)))

/-- **The defining composite of `σ1`, through `freeFreeIso`, is the adjunct of the sphere action.** -/
lemma sig_H (m : ℕ) (Z : SymmetricSpectrum) :
    (freeFreeIso 1 m C ((evSpectrum m).obj Z)).hom ≫ PsiS m Z =
      (lam0' ▷ (freeSpectrum m).obj ((evSpectrum m).obj Z)) ≫ (λ_ _).hom ≫ (freeSpectrumAdj m).counit.app Z :=
  freeRel_ext_spec ((seqFree 1).obj C) ((seqFree m).obj ((evSpectrum m).obj Z)) _ _
    ((lhs_seq m Z).trans ((seq_val m Z).trans (rhs_seq m Z).symm))

/-- **`σ1` is the sphere action**: `σ1 Z m = (t1 ▷ Z_m) ≫ actionAt Z 1 m`. -/
theorem sigma1_eq (m : ℕ) (Z : SymmetricSpectrum) :
    σ1 Z m = (toSmashPowOne C ▷ _) ≫ actionAt Z 1 m := by
  apply ((freeSpectrumAdj (1 + m)).homEquiv _ Z).symm.injective
  have hσ : ((freeSpectrumAdj (1 + m)).homEquiv _ Z).symm (σ1 Z m) =
      (freeFreeIso 1 m C ((evSpectrum m).obj Z)).inv ≫
        (lam0' ▷ (freeSpectrum m).obj ((evSpectrum m).obj Z)) ≫ (λ_ _).hom ≫ (freeSpectrumAdj m).counit.app Z :=
    Equiv.symm_apply_apply _ _
  rw [hσ, ← sig_H, Iso.inv_hom_id_assoc]
  rfl

/-- **`σ1` is the retained structure map**: `σ1 Z m ≫ Z(ordCast m) = circStruct Z m`. -/
theorem sigma1_circ (m : ℕ) (Z : SymmetricSpectrum) :
    σ1 Z m ≫ Z.X.functor.map (ordCast m) = circStruct Z m :=
  (congrArg (· ≫ Z.X.functor.map (ordCast m)) (sigma1_eq m Z)).trans (Category.assoc _ _ _)

end StableAdams.ConnectiveComplexKTheory.SymStab.SigmaSeq
