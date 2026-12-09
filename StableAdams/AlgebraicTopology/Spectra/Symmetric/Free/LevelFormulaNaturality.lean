module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Level
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic

@[expose] public section

/-!
# Natural level formula for free symmetric spectra

For `Y = F_k^{seq} S⁰` and every pointed simplicial set `K`:

* `seqFreeSmashIso k K : F_k^{seq} K ≅ Y ∧ K` (levelwise smash), natural in `K`
  (`seqFreeSmashIso_natural`);
* `dayPtSmashIso_natural`: `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` is natural in `K`;
* `levelFreeIso k m K : (F_k K)_m ≅ (F_k S⁰)_m ∧ K` and `levelFreeIso_natural`: for every based
  map `j : K ⟶ L`, `(F_k j)_m` is isomorphic in the arrow category to `(F_k S⁰)_m ◁ j`
  (`levelFreeArrowIso`).
-/

open CategoryTheory MonoidalCategory Limits Opposite
open scoped DayFunctor MonoidalCategory.ExternalProduct

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

local notation "𝔽" => FiniteBijection
local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

/-- The levelwise smash is functorial in the pointed simplicial set. -/
noncomputable def ptSmashMap {K L : PointedSSet.{0}} (j : K ⟶ L) (Y : SymmetricSequence.{0}) :
    ptSmash K Y ⟶ ptSmash L Y :=
  ⟨Functor.whiskerLeft Y.functor ((tensoringRight PointedSSet.{0}).map j)⟩

lemma ptSmashMap_app {K L : PointedSSet.{0}} (j : K ⟶ L) (Y : SymmetricSequence.{0}) (b : 𝔽) :
    (ptSmashMap j Y).natTrans.app b = Y.functor.obj b ◁ j := rfl

/-- The defining property of `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` on the Day units. -/
@[reassoc]
lemma η_dayPtSmashIso_hom (K : PointedSSet.{0}) (X Y : SymmetricSequence.{0}) (x y : 𝔽) :
    (DayFunctor.η X (ptSmash K Y)).app (x, y) ≫ (dayPtSmashIso K X Y).hom.app (x ⊗ y) =
      (α_ (X.functor.obj x) (Y.functor.obj y) K).inv ≫ ((DayFunctor.η X Y).app (x, y) ▷ K) := by
  simp only [dayPtSmashIso, Functor.leftKanExtensionUniqueOfIso_hom]
  erw [Functor.descOfIsLeftKanExtension_fac_app]
  simp [extAssoc]
  rfl

lemma assoc_whisker_aux {A B C K L : PointedSSet.{0}} (e : A ⊗ B ⟶ C) (j : K ⟶ L) :
    A ◁ (B ◁ j) ≫ (α_ A B L).inv ≫ e ▷ L = ((α_ A B K).inv ≫ e ▷ K) ≫ C ◁ j := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]

/-- **Naturality of `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` in `K`.** -/
theorem dayPtSmashIso_natural {K L : PointedSSet.{0}} (j : K ⟶ L) (X Y : SymmetricSequence.{0}) :
    (X ◁ ptSmashMap j Y).natTrans ≫ (dayPtSmashIso L X Y).hom =
      (dayPtSmashIso K X Y).hom ≫
        Functor.whiskerLeft (X ⊗ Y).functor ((tensoringRight PointedSSet.{0}).map j) := by
  apply Functor.hom_ext_of_isLeftKanExtension (X ⊗ ptSmash K Y).functor
    (DayFunctor.η X (ptSmash K Y))
  refine NatTrans.ext (funext fun p => ?_)
  obtain ⟨x, y⟩ := p
  change (DayFunctor.η X (ptSmash K Y)).app (x, y) ≫ (X ◁ ptSmashMap j Y).natTrans.app (x ⊗ y) ≫
      (dayPtSmashIso L X Y).hom.app (x ⊗ y) =
    (DayFunctor.η X (ptSmash K Y)).app (x, y) ≫ (dayPtSmashIso K X Y).hom.app (x ⊗ y) ≫
      ((X ⊗ Y).functor.obj (x ⊗ y) ◁ j)
  rw [DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc, η_dayPtSmashIso_hom,
    η_dayPtSmashIso_hom_assoc]
  exact assoc_whisker_aux _ j

section seqFree

variable (k : ℕ)

/-- `Y = F_k^{seq} S⁰`. -/
noncomputable abbrev Yk : SymmetricSequence.{0} := (seqFree k).obj (𝟙_ PointedSSet.{0})

/-- `∐_{k → b} K`. -/
noncomputable abbrev SK (K : PointedSSet.{0}) (b : 𝔽) : PointedSSet.{0} := ∐ fun _ : 𝔪 k ⟶ b => K

/-- `(∐_{k → b} S⁰) ∧ K`. -/
noncomputable abbrev SU (K : PointedSSet.{0}) (b : 𝔽) : PointedSSet.{0} :=
  (∐ fun _ : 𝔪 k ⟶ b => 𝟙_ PointedSSet.{0}) ⊗ K

/-- `∐ K ⟶ (∐ S⁰) ∧ K`. -/
noncomputable def psiApp (K : PointedSSet.{0}) (b : 𝔽) : SK k K b ⟶ SU k K b :=
  Sigma.desc fun f => (λ_ K).inv ≫ (Sigma.ι (fun _ : 𝔪 k ⟶ b => 𝟙_ PointedSSet.{0}) f ▷ K)

/-- The inverse `(∐ S⁰) ∧ K ⟶ ∐ K`. -/
noncomputable def psiInvApp (K : PointedSSet.{0}) (b : 𝔽) : SU k K b ⟶ SK k K b :=
  descR (fun _ : 𝔪 k ⟶ b => 𝟙_ PointedSSet.{0}) K fun f =>
    (λ_ K).hom ≫ Sigma.ι (fun _ : 𝔪 k ⟶ b => K) f

@[reassoc]
lemma ι_psiApp (K : PointedSSet.{0}) (b : 𝔽) (f : 𝔪 k ⟶ b) :
    Sigma.ι (fun _ : 𝔪 k ⟶ b => K) f ≫ psiApp k K b =
      (λ_ K).inv ≫ (Sigma.ι (fun _ : 𝔪 k ⟶ b => 𝟙_ PointedSSet.{0}) f ▷ K) :=
  Sigma.ι_desc _ _

@[reassoc]
lemma ι_psiInvApp (K : PointedSSet.{0}) (b : 𝔽) (f : 𝔪 k ⟶ b) :
    (Sigma.ι (fun _ : 𝔪 k ⟶ b => 𝟙_ PointedSSet.{0}) f ▷ K) ≫ psiInvApp k K b =
      (λ_ K).hom ≫ Sigma.ι (fun _ : 𝔪 k ⟶ b => K) f :=
  ι_descR _ _ _ _

/-- `∐_{k→b} Z ⟶ ∐_{k→b'} Z` induced by `u : b ⟶ b'`. -/
noncomputable abbrev reidx (Z : PointedSSet.{0}) {b b' : 𝔽} (u : b ⟶ b') : (∐ fun _ : 𝔪 k ⟶ b => Z) ⟶
    (∐ fun _ : 𝔪 k ⟶ b' => Z) :=
  Sigma.desc fun g => Sigma.ι (fun _ : 𝔪 k ⟶ b' => Z) (g ≫ u)

lemma psi_nat (K : PointedSSet.{0}) {b b' : 𝔽} (u : b ⟶ b') :
    reidx k K u ≫ psiApp k K b' = psiApp k K b ≫ (reidx k (𝟙_ PointedSSet.{0}) u ▷ K) := by
  apply Sigma.hom_ext
  intro f
  rw [Sigma.ι_desc_assoc, ι_psiApp, ι_psiApp_assoc, ← comp_whiskerRight, Sigma.ι_desc]

lemma psiInv_nat (K : PointedSSet.{0}) {b b' : 𝔽} (u : b ⟶ b') :
    (reidx k (𝟙_ PointedSSet.{0}) u ▷ K) ≫ psiInvApp k K b' = psiInvApp k K b ≫ reidx k K u := by
  apply descR_ext
  intro f
  rw [← comp_whiskerRight_assoc, Sigma.ι_desc, ι_psiInvApp, ι_psiInvApp_assoc, Sigma.ι_desc]

lemma psi_inv (K : PointedSSet.{0}) (b : 𝔽) : psiApp k K b ≫ psiInvApp k K b = 𝟙 _ := by
  apply Sigma.hom_ext
  intro f
  rw [ι_psiApp_assoc, ι_psiInvApp, Iso.inv_hom_id_assoc, Category.comp_id]

lemma inv_psi (K : PointedSSet.{0}) (b : 𝔽) : psiInvApp k K b ≫ psiApp k K b = 𝟙 _ := by
  apply descR_ext
  intro f
  rw [ι_psiInvApp_assoc, ι_psiApp, Iso.hom_inv_id_assoc, Category.comp_id]

/-- `∐_{k→b} K ⟶ ∐_{k→b} L` induced by `j`. -/
noncomputable abbrev coMap {K L : PointedSSet.{0}} (j : K ⟶ L) (b : 𝔽) : SK k K b ⟶ SK k L b :=
  Sigma.desc fun h => j ≫ Sigma.ι (fun _ : 𝔪 k ⟶ b => L) h

lemma psi_natK {K L : PointedSSet.{0}} (j : K ⟶ L) (b : 𝔽) :
    coMap k j b ≫ psiApp k L b = psiApp k K b ≫
      ((∐ fun _ : 𝔪 k ⟶ b => 𝟙_ PointedSSet.{0}) ◁ j) := by
  apply Sigma.hom_ext
  intro f
  rw [Sigma.ι_desc_assoc, Category.assoc, ι_psiApp, ι_psiApp_assoc, ← whisker_exchange,
    ← leftUnitor_inv_naturality_assoc]

/-- The comparison `F_k^{seq} K ⟶ Y ∧ K` as a map of symmetric sequences. -/
noncomputable def psi (K : PointedSSet.{0}) : (seqFree k).obj K ⟶ ptSmash K (Yk k) :=
  ⟨{ app := psiApp k K
     naturality := fun _ _ u => psi_nat k K u }⟩

/-- The inverse comparison. -/
noncomputable def psiInv (K : PointedSSet.{0}) : ptSmash K (Yk k) ⟶ (seqFree k).obj K :=
  ⟨{ app := psiInvApp k K
     naturality := fun _ _ u => psiInv_nat k K u }⟩

/-- **`F_k^{seq} K ≅ F_k^{seq} S⁰ ∧ K`.** -/
noncomputable def seqFreeSmashIso (K : PointedSSet.{0}) : (seqFree k).obj K ≅ ptSmash K (Yk k) where
  hom := psi k K
  inv := psiInv k K
  hom_inv_id := DayFunctor.hom_ext (NatTrans.ext (funext fun b => psi_inv k K b))
  inv_hom_id := DayFunctor.hom_ext (NatTrans.ext (funext fun b => inv_psi k K b))

/-- **Naturality of `F_k^{seq} K ≅ Y ∧ K`.** -/
theorem seqFreeSmashIso_natural {K L : PointedSSet.{0}} (j : K ⟶ L) :
    (seqFree k).map j ≫ (seqFreeSmashIso k L).hom =
      (seqFreeSmashIso k K).hom ≫ ptSmashMap j (Yk k) :=
  DayFunctor.hom_ext (NatTrans.ext (funext fun b => psi_natK k j b))

end seqFree

/-- `(F_k S⁰)_m` in the form used by the level formula. -/
noncomputable abbrev freeLevelObj (k m : ℕ) : PointedSSet.{0} :=
  (𝕊 ⊗ Yk k).functor.obj (𝔪 m)

/-- **`(F_k K)_m ≅ (F_k S⁰)_m ∧ K`.** -/
noncomputable def levelFreeIso (k m : ℕ) (K : PointedSSet.{0}) :
    (evSpectrum m).obj ((freeSpectrum k).obj K) ≅ freeLevelObj k m ⊗ K :=
  (evSeq m).mapIso (whiskerLeftIso 𝕊 (seqFreeSmashIso k K)) ≪≫
    (dayPtSmashIso K 𝕊 (Yk k)).app (𝔪 m)

lemma evSpectrum_map_freeSpectrum_map (k m : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    (evSpectrum m).map ((freeSpectrum k).map j) = (𝕊 ◁ (seqFree k).map j).natTrans.app (𝔪 m) :=
  rfl

/-- **Naturality of the level formula.** -/
theorem levelFreeIso_natural (k m : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    (evSpectrum m).map ((freeSpectrum k).map j) ≫ (levelFreeIso k m L).hom =
      (levelFreeIso k m K).hom ≫ (freeLevelObj k m ◁ j) := by
  rw [evSpectrum_map_freeSpectrum_map]
  have h1 : 𝕊 ◁ (seqFree k).map j ≫ 𝕊 ◁ (seqFreeSmashIso k L).hom =
      𝕊 ◁ (seqFreeSmashIso k K).hom ≫ 𝕊 ◁ ptSmashMap j (Yk k) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      seqFreeSmashIso_natural]
  have h2 := congrArg (fun φ => φ.natTrans.app (𝔪 m)) h1
  have h3 := NatTrans.congr_app (dayPtSmashIso_natural j 𝕊 (Yk k)) (𝔪 m)
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at h2 h3
  change (𝕊 ◁ (seqFree k).map j).natTrans.app (𝔪 m) ≫
      (𝕊 ◁ (seqFreeSmashIso k L).hom).natTrans.app (𝔪 m) ≫ (dayPtSmashIso L 𝕊 (Yk k)).hom.app (𝔪 m) =
    ((𝕊 ◁ (seqFreeSmashIso k K).hom).natTrans.app (𝔪 m) ≫
      (dayPtSmashIso K 𝕊 (Yk k)).hom.app (𝔪 m)) ≫ (freeLevelObj k m ◁ j)
  rw [reassoc_of% h2, h3, Category.assoc]
  rfl

/-- **`(F_k j)_m ≅ (F_k S⁰)_m ◁ j` in the arrow category.** -/
noncomputable def levelFreeArrowIso (k m : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    Arrow.mk ((evSpectrum m).map ((freeSpectrum k).map j)) ≅ Arrow.mk (freeLevelObj k m ◁ j) :=
  Arrow.isoMk (levelFreeIso k m K) (levelFreeIso k m L) (levelFreeIso_natural k m j).symm

end StableAdams.SectionedFibrationClassification.SymSp
