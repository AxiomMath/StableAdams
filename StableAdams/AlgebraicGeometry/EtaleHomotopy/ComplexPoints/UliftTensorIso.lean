module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison from complex points to the étale type

Let `C : SSet ⥤ SSet` be a coefficient functor with a lax monoidal structure, whose
multiplication `μ : C A ⊗ C B ⟶ C (A ⊗ B)` is the product pairing of the completion
(`bk-completion-product-pairing`; supplied as data, with its naturality as the only property
used). For a simplicial scheme `X` over `Spec K` (`K` algebraically closed), following the
proof of the paper's comparison theorem, the composite

`ét_C(Spec K) ⊗ C(X(K)) ≅ C(EGal) ⊗ C(X(K)) ⟶ C(EGal ⊗ X(K)) ≅ ét_C(X(K)_K) ⟶ ét_C(X)`

is adjoint to `η : C(X(K)) ⟶ Ét_C(X) = Map(ét_C(Spec K), ét_C(X))`. For `X = X_ℤ × Spec K`
it satisfies the Galois relation `η ≫ conj ρ = C(ρ · −) ≫ η`, where `ρ · −` is the twisted
action on `K`-points (the paper's `ρ ∘ η = η ∘ ρ⁻¹`).
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType


/-- Lifting simplicial sets commutes with products. -/
noncomputable def uliftTensorIso (A B : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj A ⊗ SSet.uliftFunctor.{u + 1, u}.obj B ≅
      SSet.uliftFunctor.{u + 1, u}.obj (A ⊗ B) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun p => ULift.up (p.1.down, p.2.down)
      invFun := fun p => (ULift.up p.down.1, ULift.up p.down.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl)

lemma uliftTensorIso_naturality {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    (uliftTensorIso A B).hom ≫ SSet.uliftFunctor.map (f ⊗ₘ g) =
      (SSet.uliftFunctor.map f ⊗ₘ SSet.uliftFunctor.map g) ≫ (uliftTensorIso A' B').hom :=
  rfl

variable {K : Type u} [Field K] [IsAlgClosed K] (Ω : Type u) [Field Ω]
  (C : SSet.{u} ⥤ SSet.{u}) [C.LaxMonoidal]

end StableAdams.EtaleHomotopyType
