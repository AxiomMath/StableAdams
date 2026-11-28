module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.LevelGenerator
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Right unitor compatibility of `F_mB ∧_𝕊 F₀K ≅ F_m(B ∧ K)` at `K = S⁰`

Model: the symmetric spectra adapted from Tau Ceti,
`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere`, universe zero.

* `freeTensorIso_inv_unitor`: on symmetric sequences,
  `F_m^{seq}(B ∧ S⁰) ≅ F_m^{seq}B ⊙ F_0^{seq}S⁰ ≅ F_m^{seq}B ⊙ 𝟙 ≅ F_m^{seq}B` is `F_m^{seq}(ρ_B)`;
* `RelSmash.relFreeIso_inv_unitor` (generic, any commutative monoid `R` and module `M`): for
  `u : Y ⟶ 𝟙` and a module map `g : R ⊗ Y ⟶ R` with underlying `R ◁ u ≫ ρ_R`,
  `M ⊗ Y ≅ M ⊗_R (R ⊗ Y) ⟶ M ⊗_R R ≅ M` (genuine relative right unitor) is `(M ◁ u) ≫ ρ_M`;
* **`freeSmashIso_inv_unitor`**: `F_m(B ∧ S⁰) ≅ F_mB ∧_𝕊 F₀S⁰ ≅ F_mB ∧_𝕊 𝕊 ≅ F_mB` (through
  `freeSmashIso`, `freeZeroUnitIso` and the genuine right unitor of the relative smash product) is
  `F_m(ρ_B)`.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel
open scoped DayFunctor

local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

namespace VEnr

/-- The shape of the unitor computation, with all objects abstract. -/
lemma unit_abs {B W D Ym Yz : PointedSSet.{0}} (ιBK : B ⊗ 𝟙_ _ ⟶ W) (inv : W ⟶ D)
    (ιB : B ⟶ Ym) (ιz' : 𝟙_ _ ⟶ Yz) (η1 : Ym ⊗ Yz ⟶ D) (h1 : ιBK ≫ inv = (ιB ⊗ₘ ιz') ≫ η1)
    (ur : D ⟶ Ym) (h4 : Ym ◁ ιz' ≫ η1 ≫ ur = (ρ_ Ym).hom) :
    ιBK ≫ inv ≫ ur = (ρ_ B).hom ≫ ιB := by
  rw [reassoc_of% h1, MonoidalCategory.tensorHom_def, Category.assoc, h4, rightUnitor_naturality]

/-- The sequence-level unitor compatibility. -/
theorem freeTensorIso_inv_unitor (m : ℕ) (B : PointedSSet.{0}) :
    (freeTensorIso m 0 B (𝟙_ _)).inv ≫ (seqFree m).obj B ◁ unitSeqIso.hom ≫
      (ρ_ ((seqFree m).obj B)).hom = (seqFree m).map (ρ_ B).hom := by
  have hR : Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B ⊗ 𝟙_ _) (𝟙 _) ≫
      ((seqFree m).map (ρ_ B).hom).natTrans.app (𝔪 m) =
        (ρ_ B).hom ≫ Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B) (𝟙 _) := by
    have h := ((seqFreeAdj m).unit.naturality (ρ_ B).hom).symm
    rw [seqFreeAdj_unit_app, seqFreeAdj_unit_app] at h
    exact h
  have hL := unit_abs _ _ _ _ _ (ι_freeTensorIso_inv m B (𝟙_ _)) _
    (unitR_gen ((seqFree m).obj B) m)
  have key : Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B ⊗ 𝟙_ _) (𝟙 _) ≫
      ((freeTensorIso m 0 B (𝟙_ _)).inv ≫ (seqFree m).obj B ◁ unitSeqIso.hom ≫
        (ρ_ ((seqFree m).obj B)).hom).natTrans.app (𝔪 m) =
      Sigma.ι (fun _ : 𝔪 m ⟶ 𝔪 m => B ⊗ 𝟙_ _) (𝟙 _) ≫
        ((seqFree m).map (ρ_ B).hom).natTrans.app (𝔪 m) :=
    hL.trans hR.symm
  exact seqFree_hom_ext m key

end VEnr

namespace RelSmash
open ModLim

section gen
variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [IsCommMonObj R] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
lemma unit_one_abs (Y : C) (u : Y ⟶ 𝟙_ C) :
    ((λ_ Y).inv ≫ (MonObj.one : 𝟙_ C ⟶ R) ▷ Y) ≫ R ◁ u ≫ (ρ_ R).hom =
      u ≫ (MonObj.one : 𝟙_ C ⟶ R) := by
  rw [Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

lemma relFree_unitor_core (M : Mod C R) (Y : C) (u : Y ⟶ 𝟙_ C) :
    M.X ◁ ((λ_ Y).inv ≫ (MonObj.one : 𝟙_ C ⟶ R) ▷ Y) ≫ M.X ◁ (R ◁ u ≫ (ρ_ R).hom) ≫
      (β_ M.X R).hom ≫ sm R M.X = M.X ◁ u ≫ (ρ_ M.X).hom := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, unit_one_abs,
    MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (M.X ◁ u ≫ ·) (ρM_one R M)

lemma ab4 {C : Type*} [Category C] {P0 P1 Q T E : C} (a : P0 ⟶ P1) (p : P1 ⟶ Q) (w : Q ⟶ T)
    (r : T ⟶ E) (k : P1 ⟶ E) (hk : p ≫ w ≫ r = k) (z : P0 ⟶ E) (hz : a ≫ k = z) :
    (a ≫ p) ≫ w ≫ r = z := by
  rw [Category.assoc, hk, hz]

lemma relFreeIso_inv_hom_eq (M : Mod C R) (Y : C) :
    (relFreeIso R M Y).inv.hom = M.X ◁ ((λ_ Y).inv ≫ (MonObj.one : 𝟙_ C ⟶ R) ▷ Y) ≫
      relπ R M (freeModule R Y) := rfl

/-- The relative-smash right unitor against a free module on a map to the unit. -/
theorem relFreeIso_inv_unitor (M : Mod C R) (Y : C) (u : Y ⟶ 𝟙_ C)
    (g : freeModule R Y ⟶ 𝟙_ (Mod C R)) (hg : g.hom = R ◁ u ≫ (ρ_ R).hom) :
    (relFreeIso R M Y).inv ≫ M ◁ g ≫ (ρ_ M).hom =
      rtModMapRight R M u ≫ (rtModUnitIso R M).hom := by
  have hk : relπ R M (freeModule R Y) ≫ (M ◁ g).hom ≫ (ρ_ M).hom.hom =
      M.X ◁ g.hom ≫ (β_ M.X R).hom ≫ sm R M.X := by
    rw [relπ_whiskerLeft_assoc, relπ_rightUnitor]
    rfl
  apply Mod.hom_ext
  rw [Mod.comp_hom', Mod.comp_hom', relFreeIso_inv_hom_eq]
  refine ab4 _ _ _ _ _ hk _ ?_
  rw [hg]
  exact (relFree_unitor_core R M Y u).trans rfl

end gen
end RelSmash

namespace VEnr
open RelSmash ModLim

lemma asm3 {C : Type*} [Category C] {A B C' D E F : C} (a : A ⟶ B) (b : B ⟶ C') (c : C' ⟶ D)
    (w : D ⟶ E) (r : E ⟶ F) (k : C' ⟶ F) (hk : c ≫ w ≫ r = k) :
    (a ≫ b ≫ c) ≫ w ≫ r = a ≫ b ≫ k := by
  rw [Category.assoc, Category.assoc, hk]

lemma iso3_inv {X Y Z W : SymmetricSpectrum} (a : X ≅ Y) (b : Y ≅ Z) (c : Z ≅ W) :
    (a ≪≫ b ≪≫ c).inv = c.inv ≫ b.inv ≫ a.inv := rfl

lemma freeSmashIso_inv_eq (m : ℕ) (B K : PointedSSet.{0}) :
    (freeSmashIso m B K).inv = (freeModuleFunctor 𝕊).map (freeTensorIso m 0 B K).inv ≫
      (freeRtModIso 𝕊 ((seqFree m).obj B) ((seqFree 0).obj K)).inv ≫
        (relFreeIso 𝕊 ((freeSpectrum m).obj B) ((seqFree 0).obj K)).inv := by
  refine (iso3_inv _ _ _).trans ?_
  rw [Functor.mapIso_inv]
  rfl

lemma coh_unitor {C : Type*} [Category C] [MonoidalCategory C] (S X Y W : C) (t : W ⟶ X ⊗ Y)
    (u : Y ⟶ 𝟙_ C) :
    S ◁ t ≫ (α_ S X Y).inv ≫ (S ⊗ X) ◁ u ≫ (ρ_ (S ⊗ X)).hom = S ◁ (t ≫ X ◁ u ≫ (ρ_ X).hom) := by
  rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_rightUnitor]
  simp only [MonoidalCategory.whiskerLeft_comp]

theorem freeSmashIso_inv_unitor (m : ℕ) (B : PointedSSet.{0}) :
    (freeSmashIso m B (𝟙_ _)).inv ≫ (freeSpectrum m).obj B ◁ freeZeroUnitIso.hom ≫
      (ρ_ ((freeSpectrum m).obj B)).hom = (freeSpectrum m).map (ρ_ B).hom := by
  have h := relFreeIso_inv_unitor 𝕊 ((freeSpectrum m).obj B) ((seqFree 0).obj (𝟙_ _))
    unitSeqIso.hom freeZeroUnitIso.hom freeZeroUnitIso_hom_hom
  rw [freeSmashIso_inv_eq]
  refine (asm3 _ _ _ _ _ _ h).trans ?_
  apply Mod.hom_ext
  have hc := (coh_unitor 𝕊 ((seqFree m).obj B) ((seqFree 0).obj (𝟙_ _)) _
    (freeTensorIso m 0 B (𝟙_ _)).inv unitSeqIso.hom).trans
      (congrArg (fun φ => 𝕊 ◁ φ) (freeTensorIso_inv_unitor m B))
  exact hc

end VEnr
end StableAdams.SectionedFibrationClassification.SymSp
