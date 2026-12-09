module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidalClosed
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFree
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Basic
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Levels of the tensor of a symmetric spectrum with a pointed simplicial set

  `(E ⊗ K)_n = (E ∧_𝕊 F₀ K)_n ≅ E_n ∧ K`   (`spTensorKLevelIso`).
-/

open CategoryTheory MonoidalCategory Limits Opposite
open scoped DayFunctor MonoidalCategory.ExternalProduct

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim

local notation "𝔽" => FiniteBijection
local notation "𝕊" => SymmetricSequence.sphere

variable (K : PointedSSet.{0})

/-- `- ∧ K ⊣ Map_*(K, -)` on pointed simplicial sets. -/
noncomputable def adjR : tensorRight K ⊣ ihom K :=
  (ihom.adjunction K).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight K)

instance : PreservesColimitsOfSize.{0, 0} (tensorRight K) := (adjR K).leftAdjoint_preservesColimits

/-- The levelwise smash `y ↦ Y_y ∧ K` of a symmetric sequence. -/
noncomputable def ptSmash (Y : SymmetricSequence.{0}) : SymmetricSequence.{0} :=
  DayFunctor.mk (Y.functor ⋙ tensorRight K)

/-- `X_x ∧ (Y_y ∧ K) ≅ (X_x ∧ Y_y) ∧ K`, natural in `(x, y)`. -/
noncomputable def extAssoc (X Y : 𝔽 ⥤ PointedSSet.{0}) :
    X ⊠ (Y ⋙ tensorRight K) ≅ (X ⊠ Y) ⋙ tensorRight K :=
  NatIso.ofComponents (fun p => (α_ (X.obj p.1) (Y.obj p.2) K).symm) (by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨f, g⟩
    simp)

/-- **`X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K`** levelwise. -/
noncomputable def dayPtSmashIso (X Y : SymmetricSequence.{0}) :
    (X ⊗ ptSmash K Y).functor ≅ (X ⊗ Y).functor ⋙ tensorRight K := by
  haveI := Functor.PreservesLeftKanExtension.preserves (G := tensorRight K)
      (F := X.functor ⊠ Y.functor) (L := tensor 𝔽) (X ⊗ Y).functor (DayFunctor.η X Y)
  exact Functor.leftKanExtensionUniqueOfIso (X ⊗ ptSmash K Y).functor
    (DayFunctor.η X (ptSmash K Y)) (extAssoc K X.functor Y.functor) _
    (Functor.whiskerRight (DayFunctor.η X Y) (tensorRight K) ≫ (Functor.associator _ _ _).hom)

/-- The whiskered adjunction `(- ∧ K) ∘ - ⊣ Map_*(K, -) ∘ -` on functors `𝔽 ⥤ PointedSSet`. -/
noncomputable def whiskAdj : (Functor.whiskeringRight 𝔽 _ _).obj (tensorRight K) ⊣
    (Functor.whiskeringRight 𝔽 _ _).obj (ihom K) := Adjunction.whiskerRight (C := 𝔽) (adjR K)

lemma whiskAdj_homEquiv_app {A B : 𝔽 ⥤ PointedSSet.{0}} (g : A ⋙ tensorRight K ⟶ B) (c : 𝔽) :
    ((whiskAdj K).homEquiv A B g).app c = (adjR K).homEquiv _ _ (g.app c) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  dsimp [whiskAdj, Adjunction.whiskerRight]
  simp

/-- Maps of Day functors are natural transformations of the underlying functors. -/
def dayNatEquiv (A B : SymmetricSequence.{0}) : (A ⟶ B) ≃ (A.functor ⟶ B.functor) where
  toFun f := f.natTrans
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Maps out of the levelwise smash of the Day unit with `K`. -/
noncomputable def unitSmashHomEquiv (H : SymmetricSequence.{0}) :
    (ptSmash K (𝟙_ SymmetricSequence.{0}) ⟶ H) ≃ (K ⟶ H.functor.obj (FiniteBijection.mk 0)) :=
  (dayNatEquiv _ _).trans <| ((whiskAdj K).homEquiv _ _).trans <|
    (dayNatEquiv (𝟙_ _) (DayFunctor.mk (H.functor ⋙ ihom K))).symm.trans <|
      (unitCorep.homEquiv).trans <| ((adjR K).homEquiv _ _).symm.trans <|
        (λ_ K).homCongr (Iso.refl _)

lemma unitSmashHomEquiv_apply (H : SymmetricSequence.{0})
    (f : ptSmash K (𝟙_ SymmetricSequence.{0}) ⟶ H) : unitSmashHomEquiv K H f =
    (λ_ K).inv ≫ DayFunctor.ν FiniteBijection PointedSSet.{0} ▷ K ≫ f.natTrans.app (𝟙_ 𝔽) := by
  simp only [unitSmashHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom,
    Category.comp_id]
  change (λ_ K).inv ≫ ((adjR K).homEquiv _ _).symm (DayFunctor.ν _ _ ≫
    ((whiskAdj K).homEquiv _ _ f.natTrans).app (𝟙_ 𝔽)) = _
  erw [whiskAdj_homEquiv_app]
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rfl

/-- The levelwise smash of the Day unit with `K` corepresents `H ↦ Hom(K, H_0)`. -/
noncomputable def unitSmashCorep :
    (evSeq 0 ⋙ coyoneda.obj (op K)).CorepresentableBy (ptSmash K (𝟙_ SymmetricSequence.{0})) where
  homEquiv {H} := unitSmashHomEquiv K H
  homEquiv_comp g f := by
    change unitSmashHomEquiv K _ (f ≫ g) = unitSmashHomEquiv K _ f ≫ g.natTrans.app (𝟙_ 𝔽)
    rw [unitSmashHomEquiv_apply, unitSmashHomEquiv_apply]
    simp only [Category.assoc]
    rfl

/-- `F₀^{seq} K ≅ 𝟙 ∧ K` (levelwise smash of the Day unit). -/
noncomputable def seqFreeUnitSmashIso :
    (seqFree 0).obj K ≅ ptSmash K (𝟙_ SymmetricSequence.{0}) :=
  (seqFreeCorep 0 K).uniqueUpToIso (unitSmashCorep K)

/-- **`(X ⊙ F₀^{seq} K)_n ≅ X_n ∧ K`** for a symmetric sequence `X`. -/
noncomputable def daySeqFreeLevelIso (X : SymmetricSequence.{0}) (n : ℕ) :
    (X ⊗ (seqFree 0).obj K).functor.obj (FiniteBijection.mk n) ≅
      X.functor.obj (FiniteBijection.mk n) ⊗ K :=
  (evSeq n).mapIso (whiskerLeftIso X (seqFreeUnitSmashIso K)) ≪≫
    (dayPtSmashIso K X (𝟙_ _)).app (FiniteBijection.mk n) ≪≫
      (tensorRight K).mapIso ((evSeq n).mapIso (ρ_ X))

/-- **Levels of the tensor**: `(E ⊗ K)_n = (E ∧_𝕊 F₀ K)_n ≅ E_n ∧ K`. -/
noncomputable def spTensorKLevelIso (E : SymmetricSpectrum) (n : ℕ) :
    ((spTensorK E).obj K).X.functor.obj (FiniteBijection.mk n) ≅
      E.X.functor.obj (FiniteBijection.mk n) ⊗ K :=
  (evSpectrum n).mapIso (relFreeIso 𝕊 E ((seqFree 0).obj K)) ≪≫ daySeqFreeLevelIso K E.X n

end StableAdams.SectionedFibrationClassification.SymSp
