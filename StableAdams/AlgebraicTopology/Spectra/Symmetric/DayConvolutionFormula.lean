module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SymmetricSequence

@[expose] public section

/-!
# The explicit formula for Day convolution of symmetric sequences

`(E ⊙ D)_m ≅ coeq( ∐_{(r,s),(r',s'), u, v, σ'} E_r ∧ D_s ⇉ ∐_{(r,s), σ} E_r ∧ D_s )`

where `σ` runs over the bijections `Fin r ⊕ Fin s → Fin m` (the morphisms
`mk r ⊗ mk s ⟶ mk m`, nonempty exactly when `r + s = m`), and the two arrows on the summand of
`(u : mk r ⟶ mk r', v : mk s ⟶ mk s', σ' : mk r' ⊗ mk s' ⟶ mk m)` are
`ι_{(r,s),(u ⊗ v) ≫ σ'}` and `(u_* ∧ v_*) ≫ ι_{(r',s'),σ'}`.  Since `u, v` are bijections they
force `r = r'`, `s = s'`, so this is exactly
`⋁_{r+s=m} (Σ_m)₊ ∧_{Σ_r × Σ_s} (E_r ∧ D_s)` with `(Σ_m)₊ ∧ X = ∐_{Σ_m} X` and the balancing
relation for `Σ_r × Σ_s` acting by block sum.
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk

variable (E D : SymmetricSequence.{u}) (m : ℕ)

/-- Summand index: a block-size pair with a bijection `mk r ⊗ mk s ⟶ mk m`. -/
abbrev DayIdx := Σ p : ℕ × ℕ, (𝔪 p.1 ⊗ 𝔪 p.2 ⟶ 𝔪 m)

/-- Relation index: `(u, v, σ')`. -/
abbrev DayRelIdx :=
  Σ q : (ℕ × ℕ) × (ℕ × ℕ), (𝔪 q.1.1 ⟶ 𝔪 q.2.1) × (𝔪 q.1.2 ⟶ 𝔪 q.2.2) × (𝔪 q.2.1 ⊗ 𝔪 q.2.2 ⟶ 𝔪 m)

/-- The summands `E_r ∧ D_s`. -/
abbrev daySummand (i : DayIdx m) : PointedSSet.{u} :=
  E.functor.obj (𝔪 i.1.1) ⊗ D.functor.obj (𝔪 i.1.2)

/-- The relation summands `E_r ∧ D_s` (indexed by the source sizes). -/
abbrev dayRelSummand (i : DayRelIdx m) : PointedSSet.{u} :=
  E.functor.obj (𝔪 i.1.1.1) ⊗ D.functor.obj (𝔪 i.1.1.2)

/-- The Day convolution indexing diagram at level `m`. -/
noncomputable abbrev dayDiagram : CostructuredArrow (tensor FiniteBijection) (𝔪 m) ⥤
    PointedSSet.{u} :=
  CostructuredArrow.proj (tensor FiniteBijection) (𝔪 m) ⋙ (E.functor ⊠ D.functor)

/-- The Day convolution cocone at level `m`. -/
noncomputable def dayConeAt : Cocone (dayDiagram E D m) :=
  (Functor.LeftExtension.mk _ (DayFunctor.η E D)).coconeAt (𝔪 m)

/-- The pointwise Kan extension property at level `m`. -/
noncomputable def dayConeAtIsColimit : IsColimit (dayConeAt E D m) :=
  LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionConvolutionExtensionUnit
    (C := FiniteBijection) (V := PointedSSet.{u}) E D (𝔪 m)

/-- The base object `((mk r, mk s), σ)` of the indexing category. -/
noncomputable abbrev dayBase (i : DayIdx m) : CostructuredArrow (tensor FiniteBijection) (𝔪 m) where
  left := (𝔪 i.1.1, 𝔪 i.1.2)
  right := ⟨⟨⟩⟩
  hom := i.2

end StableAdams.SectionedFibrationClassification.SymSp
