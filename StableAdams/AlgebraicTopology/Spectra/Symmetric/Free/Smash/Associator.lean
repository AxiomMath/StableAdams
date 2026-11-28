module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Braiding
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.DayProductAssociator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.FreeModuleAssociator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Associativity of `freeFreeIso`

* `GenFree.cF` (`cmpF` typed through `freeModuleFunctor`), `cF_nat`, `cF_natL`, `cF_natR`, `cF_assoc` (generic): naturality of the free-module comparison
  `cmpF X Y : R⊙X ∧_R R⊙Y ≅ R⊙(X ⊗ Y)` (Topology `relFreeHom_natural`, `freeRtModIso_natural`);
* `GenFree.assoc_gen`, `assoc_genO` (generic): a sequence-level associativity square lifts through `cmpF` (`assoc_cmpF`);
* `rho a b c B K L : F_{(a+b)+c}((B ∧ K) ∧ L) ⟶ F_{a+(b+c)}(B ∧ (K ∧ L))`: the relabelling, the label
  associator with the generator moved by the block associator `α_{𝔪 a,𝔪 b,𝔪 c}⁻¹`;
* **`seq_assoc`**: `(fti(a,b) ▷ F_c L) ≫ fti(a+b,c) ≫ rho = α ≫ (F_a B ◁ fti(b,c)) ≫ fti(a,b+c)`
  (`freeTensorHomEquiv_assoc`);
* **`assoc_freeFreeIso`**: the same for `freeFreeIso` of free symmetric spectra, with `𝕊⊙rho`.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FreeAssocFF

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraidSp
open scoped DayFunctor MonoidalCategory.ExternalProduct

namespace GenFree

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- `cmpF X Y`, typed through `freeModuleFunctor`. -/
def cF (X Y : C) :
    (freeModuleFunctor R).obj X ⊗ (freeModuleFunctor R).obj Y ⟶ (freeModuleFunctor R).obj (X ⊗ Y) :=
  (FreeBraidSp.GenFree.cmpF R X Y).hom

/-- Naturality of `cmpF`. -/
lemma cF_nat {X X' Y Y' : C} (x : X ⟶ X') (y : Y ⟶ Y') :
    ((freeModuleFunctor R).map x ⊗ₘ (freeModuleFunctor R).map y) ≫ cF R X' Y' =
      cF R X Y ≫ (freeModuleFunctor R).map (x ⊗ₘ y) := by
  have e1 := relFreeHom_natural R ((freeModuleFunctor R).map x) y
  have e2 := freeRtModIso_natural R x y
  change _ ≫ relFreeHom R (freeModule R X') Y' ≫ (freeRtModIso R X' Y').hom =
    (relFreeHom R (freeModule R X) Y ≫ (freeRtModIso R X Y).hom) ≫ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (freeRtModIso R X' Y').hom) e1).trans
    ((Category.assoc _ _ _).trans ((congrArg (relFreeHom R (freeModule R X) Y ≫ ·) e2).trans
      (Category.assoc _ _ _).symm)))

lemma cF_natL {X X' : C} (x : X ⟶ X') (W : C) :
    ((freeModuleFunctor R).map x ▷ (freeModuleFunctor R).obj W) ≫ cF R X' W =
      cF R X W ≫ (freeModuleFunctor R).map (x ▷ W) := by
  have h := cF_nat R x (𝟙 W)
  rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
  exact h

lemma cF_natR (X : C) {W W' : C} (y : W ⟶ W') :
    ((freeModuleFunctor R).obj X ◁ (freeModuleFunctor R).map y) ≫ cF R X W' =
      cF R X W ≫ (freeModuleFunctor R).map (X ◁ y) := by
  have h := cF_nat R (𝟙 X) y
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  exact h

lemma cF_assoc (X Y W : C) :
    (cF R X Y ▷ (freeModuleFunctor R).obj W) ≫ cF R (X ⊗ Y) W ≫ (freeModuleFunctor R).map (α_ X Y W).hom =
      (α_ _ _ _).hom ≫ ((freeModuleFunctor R).obj X ◁ cF R Y W) ≫ cF R X (Y ⊗ W) :=
  FreeAssocSp.GenFree.assoc_cmpF R X Y W

/-- **A sequence-level associativity square lifts through `cmpF`.** -/
theorem assoc_gen {X Y W X2 W2 V V' : C} (f : X ⊗ Y ⟶ X2) (g : Y ⊗ W ⟶ W2) (f' : X2 ⊗ W ⟶ V)
    (g' : X ⊗ W2 ⟶ V') (ρ : V ⟶ V')
    (hs : (f ▷ W) ≫ f' ≫ ρ = (α_ X Y W).hom ≫ (X ◁ g) ≫ g') :
    ((cF R X Y ≫ (freeModuleFunctor R).map f) ▷ (freeModuleFunctor R).obj W) ≫
        (cF R X2 W ≫ (freeModuleFunctor R).map f') ≫ (freeModuleFunctor R).map ρ =
      (α_ _ _ _).hom ≫ ((freeModuleFunctor R).obj X ◁ (cF R Y W ≫ (freeModuleFunctor R).map g)) ≫
        cF R X W2 ≫ (freeModuleFunctor R).map g' := by
  have hs' := congrArg (freeModuleFunctor R).map hs
  simp only [Functor.map_comp] at hs'
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (cF_natL R f W), hs', reassoc_of% (cF_assoc R X Y W), reassoc_of% (cF_natR R X g)]


/-- `assoc_gen` for arbitrary module objects `Mᵢ` identified with the free modules by equations
(discharged by `subst`), so that the conclusion is stated in the presentation of the `Mᵢ`. -/
theorem assoc_genO {X Y W X2 W2 V V' : C} (f : X ⊗ Y ⟶ X2) (g : Y ⊗ W ⟶ W2) (f' : X2 ⊗ W ⟶ V)
    (g' : X ⊗ W2 ⟶ V') (ρ : V ⟶ V')
    (hs : (f ▷ W) ≫ f' ≫ ρ = (α_ X Y W).hom ≫ (X ◁ g) ≫ g')
    (M1 M2 M3 M12 M23 N N' : CategoryTheory.Mod C R)
    (h1 : (freeModuleFunctor R).obj X = M1) (h2 : (freeModuleFunctor R).obj Y = M2)
    (h3 : (freeModuleFunctor R).obj W = M3) (h12 : (freeModuleFunctor R).obj X2 = M12)
    (h23 : (freeModuleFunctor R).obj W2 = M23) (hN : (freeModuleFunctor R).obj V = N)
    (hN' : (freeModuleFunctor R).obj V' = N')
    (e1 : M1 ⊗ M2 ⟶ M12)
    (he1 : HEq e1 (cF R X Y ≫ (freeModuleFunctor R).map f))
    (e2 : M2 ⊗ M3 ⟶ M23)
    (he2 : HEq e2 (cF R Y W ≫ (freeModuleFunctor R).map g))
    (e3 : M12 ⊗ M3 ⟶ N)
    (he3 : HEq e3 (cF R X2 W ≫ (freeModuleFunctor R).map f'))
    (e4 : M1 ⊗ M23 ⟶ N')
    (he4 : HEq e4 (cF R X W2 ≫ (freeModuleFunctor R).map g'))
    (ρ' : N ⟶ N') (hρ : HEq ρ' ((freeModuleFunctor R).map ρ)) :
    (e1 ▷ M3) ≫ e3 ≫ ρ' = (α_ M1 M2 M3).hom ≫ (M1 ◁ e2) ≫ e4 := by
  subst h1 h2 h3 h12 h23 hN hN'
  obtain rfl := eq_of_heq he1
  obtain rfl := eq_of_heq he2
  obtain rfl := eq_of_heq he3
  obtain rfl := eq_of_heq he4
  obtain rfl := eq_of_heq hρ
  exact assoc_gen R f g f' g' ρ hs

end GenFree

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- The relabelling `F_{(a+b)+c}((B ∧ K) ∧ L) ⟶ F_{a+(b+c)}(B ∧ (K ∧ L))`. -/
def rho (a b c : ℕ) (B K L : PointedSSet.{0}) :
    (seqFree (a + b + c)).obj ((B ⊗ K) ⊗ L) ⟶ (seqFree (a + (b + c))).obj (B ⊗ (K ⊗ L)) :=
  ((seqFreeAdj (a + b + c)).homEquiv _ _).symm
    ((α_ B K L).hom ≫ gen (a + (b + c)) (B ⊗ (K ⊗ L)) ≫
      ((seqFree (a + (b + c))).obj (B ⊗ (K ⊗ L))).functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv)

lemma gen_rho (a b c : ℕ) (B K L : PointedSSet.{0}) :
    gen (a + b + c) ((B ⊗ K) ⊗ L) ≫ (rho a b c B K L).natTrans.app (𝔪 (a + b + c)) =
      (α_ B K L).hom ≫ gen (a + (b + c)) (B ⊗ (K ⊗ L)) ≫
        ((seqFree (a + (b + c))).obj (B ⊗ (K ⊗ L))).functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv := by
  rw [gen_comp_app, rho, Equiv.apply_symm_apply]
  rfl

/-- **Associativity of `freeTensorIso`.** -/
theorem seq_assoc (a b c : ℕ) (B K L : PointedSSet.{0}) :
    ((freeTensorIso a b B K).hom ▷ fY c L) ≫ (freeTensorIso (a + b) c (B ⊗ K) L).hom ≫ rho a b c B K L =
      (α_ (fX a B) (fY b K) (fY c L)).hom ≫ (fX a B ◁ (freeTensorIso b c K L).hom) ≫
        (freeTensorIso a (b + c) B (K ⊗ L)).hom := by
  have key : ((freeTensorIso a b B K).inv ▷ fY c L) ≫ (α_ (fX a B) (fY b K) (fY c L)).hom ≫
      (fX a B ◁ (freeTensorIso b c K L).hom) ≫ (freeTensorIso a (b + c) B (K ⊗ L)).hom =
      (freeTensorIso (a + b) c (B ⊗ K) L).hom ≫ rho a b c B K L := by
    apply (freeTensorCorep (a + b) c (B ⊗ K) L).homEquiv.injective
    change freeTensorHomEquiv (a + b) c (B ⊗ K) L _ _ = freeTensorHomEquiv (a + b) c (B ⊗ K) L _ _
    rw [FreeAssoc.freeTensorHomEquiv_assoc, freeTensorHomEquiv_apply']
    simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
    rw [reassoc_of% (genPair_hom (a + b) c (B ⊗ K) L)]
    exact (gen_rho a b c B K L).symm
  rw [← key, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

lemma ffi_hom (a b : ℕ) (B K : PointedSSet.{0}) :
    (freeFreeIso a b B K).hom = GenFree.cF 𝕊 ((seqFree a).obj B) ((seqFree b).obj K) ≫
      (freeModuleFunctor 𝕊).map (freeTensorIso a b B K).hom :=
  (Category.assoc _ _ _).symm

lemma he_ab (a b : ℕ) (B K : PointedSSet.{0}) :
    HEq (freeFreeIso a b B K).hom (GenFree.cF 𝕊 (fX a B) (fY b K) ≫
      (freeModuleFunctor 𝕊).map (X := fX a B ⊗ fY b K) (freeTensorIso a b B K).hom) :=
  heq_of_eq (ffi_hom a b B K)

lemma he_bc (b c : ℕ) (K L : PointedSSet.{0}) :
    HEq (freeFreeIso b c K L).hom (GenFree.cF 𝕊 (fY b K) (fY c L) ≫
      (freeModuleFunctor 𝕊).map (X := fY b K ⊗ fY c L) (freeTensorIso b c K L).hom) :=
  heq_of_eq (ffi_hom b c K L)

lemma he_abc (a b c : ℕ) (B K L : PointedSSet.{0}) :
    HEq (freeFreeIso (a + b) c (B ⊗ K) L).hom (GenFree.cF 𝕊 ((seqFree (a + b)).obj (B ⊗ K)) (fY c L) ≫
      (freeModuleFunctor 𝕊).map (X := (seqFree (a + b)).obj (B ⊗ K) ⊗ fY c L)
        (freeTensorIso (a + b) c (B ⊗ K) L).hom) :=
  heq_of_eq (ffi_hom (a + b) c (B ⊗ K) L)

lemma he_a_bc (a b c : ℕ) (B K L : PointedSSet.{0}) :
    HEq (freeFreeIso a (b + c) B (K ⊗ L)).hom (GenFree.cF 𝕊 (fX a B) ((seqFree (b + c)).obj (K ⊗ L)) ≫
      (freeModuleFunctor 𝕊).map (X := fX a B ⊗ (seqFree (b + c)).obj (K ⊗ L))
        (freeTensorIso a (b + c) B (K ⊗ L)).hom) :=
  heq_of_eq (ffi_hom a (b + c) B (K ⊗ L))

set_option maxHeartbeats 4000000 in
/-- `GenFree.assoc_genO` restated in the monoidal structure of `SymmetricSpectrum`, for variable objects. -/
theorem assoc_specO {X Y W X2 W2 V V' : SymmetricSequence} (f : X ⊗ Y ⟶ X2) (g : Y ⊗ W ⟶ W2)
    (f' : X2 ⊗ W ⟶ V) (g' : X ⊗ W2 ⟶ V') (ρ : V ⟶ V')
    (hs : (f ▷ W) ≫ f' ≫ ρ = (α_ X Y W).hom ≫ (X ◁ g) ≫ g')
    (M1 M2 M3 M12 M23 N N' : SymmetricSpectrum)
    (h1 : (freeModuleFunctor 𝕊).obj X = M1) (h2 : (freeModuleFunctor 𝕊).obj Y = M2)
    (h3 : (freeModuleFunctor 𝕊).obj W = M3) (h12 : (freeModuleFunctor 𝕊).obj X2 = M12)
    (h23 : (freeModuleFunctor 𝕊).obj W2 = M23) (hN : (freeModuleFunctor 𝕊).obj V = N)
    (hN' : (freeModuleFunctor 𝕊).obj V' = N')
    (e1 : M1 ⊗ M2 ⟶ M12) (he1 : HEq e1 (GenFree.cF 𝕊 X Y ≫ (freeModuleFunctor 𝕊).map f))
    (e2 : M2 ⊗ M3 ⟶ M23) (he2 : HEq e2 (GenFree.cF 𝕊 Y W ≫ (freeModuleFunctor 𝕊).map g))
    (e3 : M12 ⊗ M3 ⟶ N) (he3 : HEq e3 (GenFree.cF 𝕊 X2 W ≫ (freeModuleFunctor 𝕊).map f'))
    (e4 : M1 ⊗ M23 ⟶ N') (he4 : HEq e4 (GenFree.cF 𝕊 X W2 ≫ (freeModuleFunctor 𝕊).map g'))
    (ρ' : N ⟶ N') (hρ : HEq ρ' ((freeModuleFunctor 𝕊).map ρ)) :
    (e1 ▷ M3) ≫ e3 ≫ ρ' = (α_ M1 M2 M3).hom ≫ (M1 ◁ e2) ≫ e4 :=
  GenFree.assoc_genO 𝕊 f g f' g' ρ hs M1 M2 M3 M12 M23 N N' h1 h2 h3 h12 h23 hN hN' e1 he1 e2 he2 e3 he3
    e4 he4 ρ' hρ

set_option maxHeartbeats 1000000 in
/-- **Associativity of `freeFreeIso`.** -/
theorem assoc_freeFreeIso (a b c : ℕ) (B K L : PointedSSet.{0}) :
    ((freeFreeIso a b B K).hom ▷ (freeSpectrum c).obj L) ≫ (freeFreeIso (a + b) c (B ⊗ K) L).hom ≫
        (freeModuleFunctor 𝕊).map (rho a b c B K L) =
      (α_ ((freeSpectrum a).obj B) ((freeSpectrum b).obj K) ((freeSpectrum c).obj L)).hom ≫
        ((freeSpectrum a).obj B ◁ (freeFreeIso b c K L).hom) ≫ (freeFreeIso a (b + c) B (K ⊗ L)).hom :=
  assoc_specO (X := fX a B) (Y := fY b K) (W := fY c L) (X2 := (seqFree (a + b)).obj (B ⊗ K))
    (W2 := (seqFree (b + c)).obj (K ⊗ L)) (V := (seqFree (a + b + c)).obj ((B ⊗ K) ⊗ L))
    (V' := (seqFree (a + (b + c))).obj (B ⊗ (K ⊗ L))) (freeTensorIso a b B K).hom (freeTensorIso b c K L).hom
    (freeTensorIso (a + b) c (B ⊗ K) L).hom (freeTensorIso a (b + c) B (K ⊗ L)).hom (rho a b c B K L)
    (seq_assoc a b c B K L) ((freeSpectrum a).obj B) ((freeSpectrum b).obj K) ((freeSpectrum c).obj L)
    ((freeSpectrum (a + b)).obj (B ⊗ K)) ((freeSpectrum (b + c)).obj (K ⊗ L))
    ((freeSpectrum (a + b + c)).obj ((B ⊗ K) ⊗ L)) ((freeSpectrum (a + (b + c))).obj (B ⊗ (K ⊗ L)))
    rfl rfl rfl rfl rfl rfl rfl
    (freeFreeIso a b B K).hom (he_ab a b B K) (freeFreeIso b c K L).hom (he_bc b c K L)
    (freeFreeIso (a + b) c (B ⊗ K) L).hom (he_abc a b c B K L)
    (freeFreeIso a (b + c) B (K ⊗ L)).hom (he_a_bc a b c B K L)
    ((freeModuleFunctor 𝕊).map (rho a b c B K L)) HEq.rfl

end StableAdams.ConnectiveComplexKTheory.SymStab.FreeAssocFF
