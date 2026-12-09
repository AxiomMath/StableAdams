module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Associator
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SecondTransitionLevel
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.TransitionLevel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.FreeMapRestriction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal CategoryTheory.eHomEquiv

/-!
# The second tower transition in the twist coordinates

For the twist coordinates `Ψ ≫ cotLevelIso (1+1) (C ∧ C) n` of `R (R Z)` at level `n`:

* `zrelG a b c Z : Z_{a+(b+c)} ⟶ Z_{(a+b)+c}`: the symmetric action of the block associator
  `α_{𝔪 a,𝔪 b,𝔪 c}⁻¹` (a relabelling, not a nontrivial permutation); `rhoS`, `assocS`: `rho` and
  `assoc_freeFreeIso` as maps of free symmetric spectra;
* `seq_rho`, `adj_rho`: adjuncts through `rho` acquire the label associator and `zrelG`;
* `adj_ffiLam`: the adjunct of `ffi⁻¹ ≫ (λ₀' ▷ F_m X) ≫ λ ≫ g` is `(C ◁ g♭) ≫ σ1 Z m` (`σ1`);
* `phiR`, `assoc_inv`, `hw_R`, `hphiA`: the data of `cot_square_gen` for `wR`, from
  `assoc_freeFreeIso`; `uGen`, `uGen_spec` (generic, any closed monoidal category);
* `pre_wR`: `ev_n(pre wR) ≫ cotLevelIso (1+1) (C ∧ C) n = cotLevelIso 1 C n ≫ uR Z n`;
* **`Rr_twist`**: `ev_n(R(r_Z) ≫ Ψ Z) ≫ cotLevelIso (1+1) (C ∧ C) n = cotLevelIso 1 C n ≫ uR Z n`,
  where `uR Z n = curry (α ≫ (C ◁ ev) ≫ σ1 Z (1+n) ≫ zrelG 1 1 n Z)` sends `f : Map_*(C, Z_{1+n})` to
  `(c₁, c₂) ↦ zrelG (σ1 (c₁ ∧ f c₂))`: the second transition puts the structure-map circle first.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TowerTwist

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel StableAdams.ConnectiveComplexKTheory.SymStab.FreeAssocFF
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle
local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- The relabelling `Z_{a+(b+c)} ⟶ Z_{(a+b)+c}` by the block associator. -/
def zrelG (a b c : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum (a + (b + c))).obj Z ⟶ (evSpectrum (a + b + c)).obj Z :=
  Z.X.functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv

/-- `rho`, as a map of free symmetric spectra. -/
def rhoS (a b c : ℕ) (B K L : PointedSSet.{0}) :
    (freeSpectrum (a + b + c)).obj ((B ⊗ K) ⊗ L) ⟶ (freeSpectrum (a + (b + c))).obj (B ⊗ (K ⊗ L)) :=
  (freeModuleFunctor 𝕊).map (rho a b c B K L)

/-- `assoc_freeFreeIso` with `rhoS`. -/
lemma assocS (a b c : ℕ) (B K L : PointedSSet.{0}) :
    ((freeFreeIso a b B K).hom ▷ (freeSpectrum c).obj L) ≫ (freeFreeIso (a + b) c (B ⊗ K) L).hom ≫
        rhoS a b c B K L =
      (α_ ((freeSpectrum a).obj B) ((freeSpectrum b).obj K) ((freeSpectrum c).obj L)).hom ≫
        ((freeSpectrum a).obj B ◁ (freeFreeIso b c K L).hom) ≫ (freeFreeIso a (b + c) B (K ⊗ L)).hom :=
  assoc_freeFreeIso a b c B K L

lemma freeSpectrumAdj_homEquiv (m : ℕ) (X : PointedSSet.{0}) (Z : SymmetricSpectrum)
    (f : (freeSpectrum m).obj X ⟶ Z) :
    (freeSpectrumAdj m).homEquiv X Z f =
      (seqFreeAdj m).homEquiv X Z.X ((freeModuleAdjunction 𝕊).homEquiv _ Z f) := rfl

/-- Adjuncts through the relabelling, at the level of symmetric sequences. -/
lemma seq_rho (a b c : ℕ) (B K L : PointedSSet.{0}) (H : SymmetricSequence)
    (k : (seqFree (a + (b + c))).obj (B ⊗ (K ⊗ L)) ⟶ H) :
    (seqFreeAdj (a + b + c)).homEquiv _ H (rho a b c B K L ≫ k) =
      (α_ B K L).hom ≫ (seqFreeAdj (a + (b + c))).homEquiv _ H k ≫ H.functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv := by
  rw [← gen_comp_app, ← gen_comp_app]
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  rw [← Category.assoc, gen_rho]
  simp only [Category.assoc]
  have hn := k.natTrans.naturality (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv
  exact (congrArg (fun t => (α_ B K L).hom ≫ gen (a + (b + c)) (B ⊗ (K ⊗ L)) ≫ t) hn).trans
    (congrArg ((α_ B K L).hom ≫ ·) (Category.assoc _ _ _).symm)

/-- **Adjuncts through the relabelling.** -/
lemma adj_rho (a b c : ℕ) (B K L : PointedSSet.{0}) (Z : SymmetricSpectrum)
    (ψ : (freeSpectrum (a + (b + c))).obj (B ⊗ (K ⊗ L)) ⟶ Z) :
    (freeSpectrumAdj (a + b + c)).homEquiv _ Z (rhoS a b c B K L ≫ ψ) =
      (α_ B K L).hom ≫ (freeSpectrumAdj (a + (b + c))).homEquiv _ Z ψ ≫ zrelG a b c Z := by
  have e1 := Adjunction.homEquiv_naturality_left (freeModuleAdjunction 𝕊) (rho a b c B K L) ψ
  exact (congrArg ((seqFreeAdj (a + b + c)).homEquiv _ Z.X) e1).trans
    (seq_rho a b c B K L Z.X ((freeModuleAdjunction 𝕊).homEquiv _ Z ψ))

lemma ffiInv_nat (m : ℕ) {X Y : PointedSSet.{0}} (h : X ⟶ Y) :
    (freeFreeIso 1 m C X).inv ≫ (F1C ◁ (freeSpectrum m).map h) =
      (freeSpectrum (1 + m)).map (C ◁ h) ≫ (freeFreeIso 1 m C Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← cLeftIso_natural 1 C m h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

lemma lam_move (m : ℕ) (X : PointedSSet.{0}) (Z : SymmetricSpectrum) (h : X ⟶ (evSpectrum m).obj Z) :
    (freeFreeIso 1 m C X).inv ≫ (lam0' ▷ (freeSpectrum m).obj X) ≫ (λ_ _).hom ≫
        (freeSpectrum m).map h ≫ (freeSpectrumAdj m).counit.app Z =
      (freeSpectrum (1 + m)).map (C ◁ h) ≫ ((freeFreeIso 1 m C ((evSpectrum m).obj Z)).inv ≫
          (lam0' ▷ (freeSpectrum m).obj ((evSpectrum m).obj Z)) ≫ (λ_ _).hom ≫
            (freeSpectrumAdj m).counit.app Z) := by
  have w := wx_lemma lam0' ((freeSpectrum m).map h)
  rw [← Category.assoc (λ_ _).hom, ← Category.assoc (lam0' ▷ _), ← w]
  simp only [Category.assoc]
  rw [← reassoc_of% (ffiInv_nat m h)]

/-- **The adjunct of `ffi⁻¹ ≫ (λ₀' ▷ F_m X) ≫ λ ≫ g`** is `(C ◁ g♭) ≫ σ1 Z m`. -/
lemma adj_ffiLam (m : ℕ) (X : PointedSSet.{0}) (Z : SymmetricSpectrum) (g : (freeSpectrum m).obj X ⟶ Z) :
    (freeSpectrumAdj (1 + m)).homEquiv _ Z ((freeFreeIso 1 m C X).inv ≫
        (lam0' ▷ (freeSpectrum m).obj X) ≫ (λ_ _).hom ≫ g) =
      (C ◁ (freeSpectrumAdj m).homEquiv _ Z g) ≫ σ1 Z m := by
  have hg : (freeSpectrum m).map ((freeSpectrumAdj m).homEquiv _ Z g) ≫ (freeSpectrumAdj m).counit.app Z = g :=
    (Adjunction.homEquiv_counit _ _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_naturality_left_symm]
  have hσ : ((freeSpectrumAdj (1 + m)).homEquiv _ Z).symm (σ1 Z m) =
      (freeFreeIso 1 m C ((evSpectrum m).obj Z)).inv ≫
        (lam0' ▷ (freeSpectrum m).obj ((evSpectrum m).obj Z)) ≫ (λ_ _).hom ≫ (freeSpectrumAdj m).counit.app Z :=
    Equiv.symm_apply_apply _ _
  rw [hσ, ← lam_move, hg]

/-- The map `φ S : F_{(1+1)+n}((C ∧ C) ∧ S) ⟶ F_{1+n}(C ∧ S)` describing `wR` through `freeFreeIso`. -/
def phiR (n : ℕ) (S : PointedSSet.{0}) :
    (freeSpectrum (1 + 1 + n)).obj ((C ⊗ C) ⊗ S) ⟶ (freeSpectrum (1 + n)).obj (C ⊗ S) :=
  rhoS 1 1 n C C S ≫ (freeFreeIso 1 (1 + n) C (C ⊗ S)).inv ≫
    (lam0' ▷ (freeSpectrum (1 + n)).obj (C ⊗ S)) ≫ (λ_ _).hom

/-- `ffi(1,1)⁻¹ ▷ F_n S ≫ α ≫ F_1C ◁ ffi(1,n) = ffi(2,n) ≫ 𝕊⊙rho ≫ ffi(1,1+n)⁻¹`. -/
lemma assoc_inv (n : ℕ) (S : PointedSSet.{0}) :
    ((freeFreeIso 1 1 C C).inv ▷ (freeSpectrum n).obj S) ≫
        (α_ ((freeSpectrum 1).obj C) ((freeSpectrum 1).obj C) ((freeSpectrum n).obj S)).hom ≫
          ((freeSpectrum 1).obj C ◁ (freeFreeIso 1 n C S).hom) =
      (freeFreeIso (1 + 1) n (C ⊗ C) S).hom ≫ rhoS 1 1 n C C S ≫
        (freeFreeIso 1 (1 + n) C (C ⊗ S)).inv := by
  have hA := assocS 1 1 n C C S
  rw [← cancel_mono (freeFreeIso 1 (1 + n) C (C ⊗ S)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hA, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- **`hw` for `wR`.** -/
lemma hw_R (n : ℕ) (S : PointedSSet.{0}) :
    (TowerLevel2.wR ▷ (freeSpectrum n).obj S) ≫ (freeFreeIso 1 n C S).hom =
      (freeFreeIso (1 + 1) n (C ⊗ C) S).hom ≫ phiR n S := by
  have hx := wx_lemma lam0' (freeFreeIso 1 n C S).hom
  have hl := leftUnitor_whiskerRight ((freeSpectrum 1).obj C) ((freeSpectrum n).obj S)
  have hn := associator_naturality_left lam0' ((freeSpectrum 1).obj C) ((freeSpectrum n).obj S)
  simp only [TowerLevel2.wR, TwistBlock.ffi, comp_whiskerRight, Category.assoc, phiR]
  rw [hl]
  simp only [Category.assoc]
  rw [reassoc_of% hn, hx.symm, reassoc_of% (assoc_inv n S)]

section Gen

variable {D : Type*} [Category D] [MonoidalCategory D] [MonoidalClosed D]

/-- Generic: `Map(A, Y) ⟶ Map(A ⊗ A, X)`, `f ↦ ((a₁, a₂) ↦ s (a₁ ∧ f a₂))`. -/
def uGen (A Y X : D) (s : A ⊗ Y ⟶ X) : (ihom A).obj Y ⟶ (ihom (A ⊗ A)).obj X :=
  curry ((α_ A A _).hom ≫ (A ◁ (ihom.ev A).app Y) ≫ s)

/-- Generic: `uncurry (curry k ≫ uGen s) = α ≫ (A ◁ k) ≫ s`. -/
lemma uGen_spec (A S Y X : D) (k : A ⊗ S ⟶ Y) (s : A ⊗ Y ⟶ X) :
    uncurry (curry k ≫ uGen A Y X s) = (α_ A A S).hom ≫ (A ◁ k) ≫ s := by
  rw [uncurry_natural_left, uGen, uncurry_curry, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_curry]

end Gen

/-- The level map `Map_*(C, Z_{1+n}) ⟶ Map_*(C ∧ C, Z_{(1+1)+n})`,
`f ↦ ((c₁, c₂) ↦ zrelG (σ1 (c₁ ∧ f c₂)))`. -/
def uR (Z : SymmetricSpectrum) (n : ℕ) :=
  uGen C ((evSpectrum (1 + n)).obj Z) ((evSpectrum (1 + 1 + n)).obj Z) (σ1 Z (1 + n) ≫ zrelG 1 1 n Z)

lemma phiR_comp (n : ℕ) (S : PointedSSet.{0}) {Z : SymmetricSpectrum} (g : (freeSpectrum (1 + n)).obj (C ⊗ S) ⟶ Z) :
    phiR n S ≫ g = rhoS 1 1 n C C S ≫ ((freeFreeIso 1 (1 + n) C (C ⊗ S)).inv ≫
      (lam0' ▷ (freeSpectrum (1 + n)).obj (C ⊗ S)) ≫ (λ_ _).hom ≫ g) := by
  simp only [phiR, Category.assoc]

lemma hphiA (n : ℕ) (S : PointedSSet.{0}) {Z : SymmetricSpectrum} (g : (freeSpectrum (1 + n)).obj (C ⊗ S) ⟶ Z) :
    (freeSpectrumAdj (1 + 1 + n)).homEquiv _ _ (phiR n S ≫ g) =
      (α_ C C S).hom ≫ (C ◁ (freeSpectrumAdj (1 + n)).homEquiv _ _ g) ≫ σ1 Z (1 + n) ≫ zrelG 1 1 n Z := by
  rw [phiR_comp, adj_rho, adj_ffiLam, Category.assoc]

/-- Restriction along `wR` at level `n`, in the twist and `cotLevelIso 1` coordinates. -/
theorem pre_wR (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map ((pre (A := (freeSpectrum 1).obj C) TowerLevel2.wR).app Z) ≫
        (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z =
      (cotLevelIso 1 C n).hom.app Z ≫ uR Z n :=
  CotGen.cot_square_gen (1 + 1) 1 (C ⊗ C) C n Z TowerLevel2.wR (uR Z n) (phiR n) (hw_R n)
    (fun S g => (hphiA n S g).trans (uGen_spec _ _ _ _ _ _).symm)

/-- `pre wR` with its target written `F1C` or `F_1 C` (definitionally equal presentations). -/
lemma pre_wR_F1C (Z : SymmetricSpectrum) :
    (pre (A := F1C) TowerLevel2.wR).app Z = (pre (A := (freeSpectrum 1).obj C) TowerLevel2.wR).app Z := rfl

/-- `Rr_Psi` at level `n`, followed by `cotLevelIso (1+1) (C ∧ C) n`. -/
lemma Rr_Psi_cot (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map ((ihom F1C).map (rMap Z) ≫ TwistBlock.Ψ Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z =
      (evSpectrum n).map ((pre (A := F1C) TowerLevel2.wR).app Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z :=
  congrArg (fun x => (evSpectrum n).map x ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z) (TowerLevel2.Rr_Psi Z)

lemma pre_wR_F1C_cot (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map ((pre (A := F1C) TowerLevel2.wR).app Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z =
      (evSpectrum n).map ((pre (A := (freeSpectrum 1).obj C) TowerLevel2.wR).app Z) ≫
        (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z :=
  congrArg (fun x => (evSpectrum n).map x ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z) (pre_wR_F1C Z)

/-- **The second tower transition in the twist coordinates.** -/
theorem Rr_twist (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map ((ihom F1C).map (rMap Z) ≫ TwistBlock.Ψ Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z =
      (cotLevelIso 1 C n).hom.app Z ≫ uR Z n :=
  (Rr_Psi_cot n Z).trans ((pre_wR_F1C_cot n Z).trans (pre_wR n Z))

end StableAdams.ConnectiveComplexKTheory.SymStab.TowerTwist
