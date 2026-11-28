module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.WeakEquivalence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Union
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

noncomputable section

namespace StableAdams.RigidQuotientQuasiIso

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {X Y : SSet.{w}} (f : X ⟶ Y)

def QuasiIsoOn (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∃ h : MapsTo f A B, QuasiIso (SSet.chainComplexMap (rest f h) R)

theorem QuasiIsoOn.congr {A A' : X.Subcomplex} {B B' : Y.Subcomplex}
    (hA : A = A') (hB : B = B') (h : QuasiIsoOn R f A B) :
    QuasiIsoOn R f A' B' := by
  subst hA
  subst hB
  exact h

theorem quasiIsoOn_bot : QuasiIsoOn R f ⊥ ⊥ := by
  have h : MapsTo f ⊥ ⊥ := by
    intro k y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := hy
    exact hx.elim
  refine ⟨h, ?_⟩
  have : IsIso (rest f h) :=
    ⟨⟨SSet.Subcomplex.isInitialBot.to _, SSet.Subcomplex.isInitialBot.hom_ext _ _,
      SSet.Subcomplex.isInitialBot.hom_ext _ _⟩⟩
  change QuasiIso (((SSet.chainComplexFunctor C).obj R).map (rest f h))
  infer_instance

theorem quasiIsoOn_range {P P' : SSet.{w}}
    (i : P ⟶ X) [Mono i] (i' : P' ⟶ Y) [Mono i'] (φ : P ⟶ P')
    (hφ : QuasiIso (SSet.chainComplexMap φ R)) (hc : i ≫ f = φ ≫ i') :
    QuasiIsoOn R f (SSet.Subcomplex.range i) (SSet.Subcomplex.range i') := by
  have hm : MapsTo f (SSet.Subcomplex.range i) (SSet.Subcomplex.range i') := by
    intro k y hy
    obtain ⟨⟨x, ⟨a, rfl⟩⟩, rfl⟩ := hy
    exact ⟨φ.app k a, (congrArg (fun g ↦ g.app k a) hc).symm⟩
  refine ⟨hm, ?_⟩
  have e : SSet.Subcomplex.toRange i ≫ rest f hm =
      φ ≫ SSet.Subcomplex.toRange i' :=
    (cancel_mono (SSet.Subcomplex.range i').ι).1 (by
      rw [Category.assoc, rest_ι, ← Category.assoc, SSet.Subcomplex.toRange_ι,
        Category.assoc, SSet.Subcomplex.toRange_ι, hc])
  have e' : rest f hm =
      inv (SSet.Subcomplex.toRange i) ≫ φ ≫ SSet.Subcomplex.toRange i' :=
    (IsIso.eq_inv_comp _).2 e
  change QuasiIso (((SSet.chainComplexFunctor C).obj R).map (rest f hm))
  rw [e', Functor.map_comp, Functor.map_comp]
  infer_instance

theorem QuasiIsoOn.sup {A₁ A₂ : X.Subcomplex} {B₁ B₂ : Y.Subcomplex}
    (h₁ : QuasiIsoOn R f A₁ B₁) (h₂ : QuasiIsoOn R f A₂ B₂)
    (h₃ : QuasiIsoOn R f (A₁ ⊓ A₂) (B₁ ⊓ B₂)) :
    QuasiIsoOn R f (A₁ ⊔ A₂) (B₁ ⊔ B₂) := by
  obtain ⟨m₁, q₁⟩ := h₁
  obtain ⟨m₂, q₂⟩ := h₂
  obtain ⟨m₃, q₃⟩ := h₃
  refine ⟨mapsTo_sup m₁ m₂, ?_⟩
  exact StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.quasiIso_chainComplexMap_of_isPushout R
    (SSet.Subcomplex.BicartSq.isPushout
      (⟨rfl, rfl⟩ : SSet.Subcomplex.BicartSq (A₁ ⊓ A₂) A₁ A₂ (A₁ ⊔ A₂)))
    (SSet.Subcomplex.BicartSq.isPushout
      (⟨rfl, rfl⟩ : SSet.Subcomplex.BicartSq (B₁ ⊓ B₂) B₁ B₂ (B₁ ⊔ B₂)))
    (rest f m₃) (rest f m₁) (rest f m₂) (rest f (mapsTo_sup m₁ m₂))
    ((cancel_mono B₁.ι).1 rfl) ((cancel_mono B₂.ι).1 rfl)
    ((cancel_mono (B₁ ⊔ B₂).ι).1 rfl) ((cancel_mono (B₁ ⊔ B₂).ι).1 rfl)
    q₃ q₁ q₂

end StableAdams.RigidQuotientQuasiIso
