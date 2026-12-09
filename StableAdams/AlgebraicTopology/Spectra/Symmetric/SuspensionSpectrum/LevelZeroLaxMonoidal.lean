module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Basic
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Topology.MetricSpace.Bounded
public import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFree

@[expose] public section

/-!
# Level-zero evaluation of symmetric spectra is lax symmetric monoidal

Model: the Tau Ceti
`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere` (universe zero).

* `RelSmash.forgetLaxBraided` (generic support): for a commutative monoid `R` in a symmetric
  monoidal category, the forgetful functor `Mod C R ⥤ C` is lax braided for the relative tensor
  product, with `ε = η_R : 𝟙 ⟶ R` and `μ = relπ : E ⊗ D ⟶ E ⊗_R D`.
* `evSeqZeroLaxBraided`: evaluation of symmetric sequences at `Fin 0` is lax braided for the Day
  convolution, with `ε = ν : S⁰ ⟶ 𝟙_0` and `μ = η_{X,Y}(0,0) : X_0 ∧ Y_0 ⟶ (X ⊙ Y)_0`.
* hence `evSpectrum 0 = Mod.forget ⋙ evSeq 0` is lax braided.
-/

universe v u

open CategoryTheory MonoidalCategory Limits BraidedCategory

set_option linter.unusedSectionVars false

namespace StableAdams.SectionedFibrationClassification.SymSp.RelSmash

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The forgetful functor from modules over a commutative monoid is lax braided for the relative
tensor product: `μ` is the quotient map `E ⊗ D ⟶ E ⊗_R D` and `ε` the unit of `R`. -/
noncomputable instance forgetLaxBraided : (Mod.forget (D := C) R).LaxBraided where
  ε := (MonObj.one : 𝟙_ C ⟶ R)
  μ E D := relπ R E D
  μ_natural_left f D := (relπ_whiskerRight R f D).symm
  μ_natural_right {_ _} E g := (relπ_whiskerLeft R E g).symm
  associativity E D G := relπ_associator_hom R E D G
  left_unitality E :=
    (ModLim.one_sm R E.X).symm.trans
      (congrArg (fun k => (MonObj.one : 𝟙_ C ⟶ R) ▷ E.X ≫ k) (relπ_leftUnitor R E).symm)
  right_unitality E :=
    (ρM_one R E).symm.trans
      (congrArg (fun k => E.X ◁ (MonObj.one : 𝟙_ C ⟶ R) ≫ k) (relπ_rightUnitor R E).symm)
  braided E D := relπ_relBraidHom R E D

lemma forget_μ (E D : Mod C R) :
    Functor.LaxMonoidal.μ (Mod.forget (D := C) R) E D = relπ R E D := rfl

lemma forget_ε : Functor.LaxMonoidal.ε (Mod.forget (D := C) R) = (MonObj.one : 𝟙_ C ⟶ R) := rfl

end StableAdams.SectionedFibrationClassification.SymSp.RelSmash

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk

lemma finBij_zero_hom_eq_id (f : 𝔪 0 ⟶ 𝔪 0) : f = 𝟙 _ :=
  Subsingleton.elim (α := 𝟙_ FiniteBijection ⟶ 𝟙_ FiniteBijection) _ _

/-- The level-zero Day unit `X_0 ∧ Y_0 ⟶ (X ⊙ Y)_0`. -/
noncomputable def μ0 (X Y : SymmetricSequence.{0}) :
    (evSeq 0).obj X ⊗ (evSeq 0).obj Y ⟶ (evSeq 0).obj (X ⊗ Y) :=
  (DayFunctor.η X Y).app (𝔪 0, 𝔪 0)

/-- Evaluation at `Fin 0` is lax braided for the Day convolution of symmetric sequences. -/
noncomputable instance evSeqZeroLaxBraided : (evSeq 0).LaxBraided where
  ε := DayFunctor.ν FiniteBijection PointedSSet.{0}
  μ := μ0
  μ_natural_left {X Y} f X' :=
    (DayFunctor.η_app_comp_whiskerRight_natTrans_app f X' (𝔪 0) (𝔪 0)).symm
  μ_natural_right {X Y} X' f :=
    (DayFunctor.η_app_comp_whiskerLeft_natTrans_app X' f (𝔪 0) (𝔪 0)).symm
  associativity X Y Z := by
    have h := DayFunctor.η_app_whiskerRight_comp_η_app_comp_associator_hom_natTrans_app X Y Z
      (𝔪 0) (𝔪 0) (𝔪 0)
    rw [finBij_zero_hom_eq_id (α_ (𝔪 0) (𝔪 0) (𝔪 0)).inv] at h
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  left_unitality X := by
    have h := DayFunctor.ν_whiskerRight_comp_η_app_comp_leftUnitor_hom_natTrans_app X (𝔪 0)
    rw [finBij_zero_hom_eq_id (λ_ (𝔪 0)).inv] at h
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h.symm
  right_unitality X := by
    have h := DayFunctor.whiskerLeft_ν_comp_η_app_comp_rightUnitor_hom_natTrans_app X (𝔪 0)
    rw [finBij_zero_hom_eq_id (ρ_ (𝔪 0)).inv] at h
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h.symm
  braided X Y := by
    have h := DayFunctor.η_app_comp_braiding_hom_natTrans_app X Y (𝔪 0) (𝔪 0)
    rw [finBij_zero_hom_eq_id (β_ (𝔪 0) (𝔪 0)).hom] at h
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

lemma evSeqZero_μ (X Y : SymmetricSequence.{0}) :
    Functor.LaxMonoidal.μ (evSeq 0) X Y = μ0 X Y := rfl

lemma evSeqZero_ε :
    Functor.LaxMonoidal.ε (evSeq 0) = DayFunctor.ν FiniteBijection PointedSSet.{0} := rfl

end StableAdams.SectionedFibrationClassification.SymSp
