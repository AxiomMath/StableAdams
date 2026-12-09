module

public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence

@[expose] public section

/-!
# Compact-test evaluation and composition

* `evK : C(A ×ₖ [A, Z]ₖ, Z)`, `(a, f) ↦ f a` (`evK_apply`);
* `compK : C([A, B]ₖ ×ₖ [B, Z]ₖ, [A, Z]ₖ)`, `(f, g) ↦ g ∘ f` (`compK_apply`): joint composition,
  the adjoint of `(a, (f, g)) ↦ g (f a)`; no local compactness is assumed;
* `homComp`: composition of compact-test maps.
-/

open Topology

noncomputable section

universe u v w x

namespace StableAdams.ConnectiveComplexKTheory.Principalization

open StableAdams.ArithmeticFractureSquare.CompactTest

variable {A : Type v} {B : Type w} {Z : Type x} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace Z]

/-- **Joint evaluation** `A ×ₖ [A, Z]ₖ → Z`. -/
def evK : C(kProd.{u} A (kHom.{u} A Z), Z) := expEquiv.symm (ContinuousMap.id _)

@[simp] theorem evK_apply (a : A) (f : kHom.{u} A Z) :
    evK (WithGeneratedByTopology.equiv.symm (a, f)) = WithGeneratedByTopology.equiv f a := rfl

/-- Composition of compact-test maps. -/
def homComp (f : Hom.{u} A B) (g : Hom.{u} B Z) : Hom.{u} A Z := ContinuousMapGeneratedBy.comp g f

@[simp] theorem homComp_apply (f : Hom.{u} A B) (g : Hom.{u} B Z) (a : A) :
    homComp f g a = g (f a) := rfl

/-- The map `A ×ₖ ([A, B]ₖ ×ₖ [B, Z]ₖ) → Z`, `(a, (f, g)) ↦ g (f a)`. -/
def compKAdj : C(kProd.{u} A (kProd.{u} (kHom.{u} A B) (kHom.{u} B Z)), Z) :=
  (evK.{u} (A := B) (Z := Z)).comp ((kProdMap.{u} (evK.{u} (A := A) (Z := B))
    (ContinuousMap.id (kHom.{u} B Z))).comp
    ⟨(kAssoc.{u} (A := A) (B := kHom.{u} A B) (C := kHom.{u} B Z)).symm,
      (kAssoc.{u} (A := A) (B := kHom.{u} A B) (C := kHom.{u} B Z)).symm.continuous⟩)

/-- **Joint composition** `[A, B]ₖ ×ₖ [B, Z]ₖ → [A, Z]ₖ`. -/
def compK : C(kProd.{u} (kHom.{u} A B) (kHom.{u} B Z), kHom.{u} A Z) := expEquiv compKAdj.{u}

@[simp] theorem compK_apply (f : kHom.{u} A B) (g : kHom.{u} B Z) :
    WithGeneratedByTopology.equiv (compK (WithGeneratedByTopology.equiv.symm (f, g))) =
      homComp (WithGeneratedByTopology.equiv f) (WithGeneratedByTopology.equiv g) := by
  apply ContinuousMapGeneratedBy.ext
  funext a
  rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
