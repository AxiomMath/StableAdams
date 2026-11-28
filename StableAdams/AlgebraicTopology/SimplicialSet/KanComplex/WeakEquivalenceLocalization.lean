module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.HomotopyInitial
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import Mathlib.CategoryTheory.Localization.Construction
public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.PathPullbackHypercover
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne

@[expose] public section

/-!
# Simplicially homotopic maps in the weak-equivalence localization

`Ho` is the localization of `SSet` at the Kan–Quillen weak equivalences
`StableAdams.GammaSpaceHomotopyTheory.SSetW.weakEquivalences`, with localization functor `toHo`.

`Q_map_eq_of_homotopy`: simplicially homotopic maps become equal in `Ho`. The proof uses that
both ends `X ⟶ X ⊗ Δ[1]` are anodyne, hence weak equivalences, with the common retraction
`X ⊗ Δ[1] ⟶ X`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory MonoidalCategory

namespace StableAdams.EtaleHomotopyType

open PathPullback HoLim

/-- **The homotopy category of simplicial sets**: the localization at the Kan–Quillen weak
equivalences. -/
abbrev Ho : Type (u + 1) := (SSetW.weakEquivalences.{u}).Localization

/-- The localization functor. -/
abbrev toHo : SSet.{u} ⥤ Ho.{u} := (SSetW.weakEquivalences.{u}).Q

/-- **Simplicially homotopic maps are equal in the homotopy category.** -/
theorem Q_map_eq_of_homotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    toHo.map f = toHo.map g := by
  have hA := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences.{u}
  have h₀ := isWeakEquivalence_ι hA 0 (X := X)
  have h₁ := isWeakEquivalence_ι hA 1 (X := X)
  rw [← ι₀_eq] at h₀
  rw [← ι₁_eq] at h₁
  have : IsIso (toHo.map (ι₀ : X ⟶ X ⊗ Δ[1])) := (SSetW.weakEquivalences.{u}).Q_inverts _ h₀
  have e₀ : toHo.map (ι₀ : X ⟶ X ⊗ Δ[1]) ≫ toHo.map (CartesianMonoidalCategory.fst X Δ[1]) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ι₀_fst, CategoryTheory.Functor.map_id]
  have e₁ : toHo.map (ι₁ : X ⟶ X ⊗ Δ[1]) ≫ toHo.map (CartesianMonoidalCategory.fst X Δ[1]) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ι₁_fst, CategoryTheory.Functor.map_id]
  have : IsIso (toHo.map (CartesianMonoidalCategory.fst X Δ[1])) := by
    rw [IsIso.eq_inv_of_hom_inv_id e₀]
    infer_instance
  have e : toHo.map (ι₀ : X ⟶ X ⊗ Δ[1]) = toHo.map ι₁ :=
    (cancel_mono (toHo.map (CartesianMonoidalCategory.fst X Δ[1]))).1 (e₀.trans e₁.symm)
  have a₀ := congrArg toHo.map H.h₀
  have a₁ := congrArg toHo.map H.h₁
  rw [CategoryTheory.Functor.map_comp] at a₀ a₁
  rw [← a₀, ← a₁, e]

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (X : AlgebraicGeometry.Scheme.{u})

end StableAdams.EtaleHomotopyType
