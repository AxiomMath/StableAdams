module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.UliftTensorIso
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Discrete
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.TautologicalMap
import StableAdams.Tactic.Extensions

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open MonoidalClosed StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories HoLim

namespace StableAdams.ComplexPointsEtaleComparison

/-- A binary pairing natural in both variables; no unit or coherence is assumed. -/
structure NaturalPairing (C : SSet.{u} ⥤ SSet.{u}) where
  μ : ∀ A B, C.obj A ⊗ C.obj B ⟶ C.obj (A ⊗ B)
  naturality : ∀ {A A' B B'} (f : A ⟶ A') (g : B ⟶ B'),
    μ A B ≫ C.map (f ⊗ₘ g) = (C.map f ⊗ₘ C.map g) ≫ μ A' B'

variable {K : Type u} [Field K] [IsAlgClosed K] (Ω : Type u) [Field Ω]
  (C : SSet.{u} ⥤ SSet.{u}) (P : NaturalPairing C)

/-- The pairing `ét_C(Spec K) ⊗ C(X(K)) ⟶ ét_C(X)`. -/
noncomputable def etaPair (X : SimplicialObject Scheme.{u})
    (π : X ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of K))) :
    etC Ω C (constSpec K) ⊗ SSet.uliftFunctor.{u + 1, u}.obj (C.obj (complexPoints K X π)) ⟶
      etC Ω C X :=
  ((etSpecIso C).hom ▷ _) ≫ (uliftTensorIso _ _).hom ≫
    SSet.uliftFunctor.map (P.μ _ _) ≫ (etDiscreteIso C _).inv ≫
      etMap C (taut X π)

/-- **The comparison `η : C(X(K)) ⟶ Ét_C(X)`.** -/
noncomputable def etaH (X : SimplicialObject Scheme.{u})
    (π : X ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of K))) :
    SSet.uliftFunctor.{u + 1, u}.obj (C.obj (complexPoints K X π)) ⟶
      (ihom (etC Ω C (constSpec K))).obj (etC Ω C X) :=
  curry (etaPair Ω C P X π)

end StableAdams.ComplexPointsEtaleComparison
