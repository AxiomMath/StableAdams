/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.StalkMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.Equalizer

@[expose] public section

/-!
# Reducing neighbourhood lifting to affine neighbourhoods

For `f : X ⟶ Y` and a geometric point `x̄` of `X` over `ȳ`, write `LiftsAt xb V v` when the
étale neighbourhood `(V, v)` of `x̄` receives a map from some base-changed neighbourhood
`(W ×_Y X, (w, x̄))`. This is condition (1) of the cofinality criterion `isIso_stalkMap_of_exists` at `(V, v)`.

* `LiftsAt.map`: the condition passes to coarser neighbourhoods;
* `exists_spec_refine`: every étale neighbourhood is refined by one whose underlying scheme is
  `Spec R`, mapping to it by an open immersion (`Spec Ω` has a single point);
* **`liftsAt_of_spec`**: condition (1) holds for all neighbourhoods as soon as it holds for those
  of the form `(Spec R ⟶ X, v)`;
* **`isIso_stalkMap_closedImmersion_of_spec`**: for a closed immersion, the stalk comparison is an
  isomorphism once affine neighbourhoods lift (with `isIso_stalkMap_closedImmersion_of_lift`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {yb : Spec (.of Ω) ⟶ Y}

/-- The étale `X`-scheme given by an étale morphism `h : T ⟶ X`. -/
abbrev etOf {T X : Scheme.{u}} (h : T ⟶ X) (hh : Etale h) : X.Etale :=
  MorphismProperty.Over.mk ⊤ h hh

/-- **Condition (1) at a neighbourhood**: `(V, v)` is dominated by a base-changed one. -/
def LiftsAt (xb : FibPt f yb) (V : X.Etale) (v : (X.pointSmallEtale xb.1).fiber.obj V) : Prop :=
  ∃ (W : Y.Etale) (w : (Y.pointSmallEtale yb).fiber.obj W) (g : (etPull f).obj W ⟶ V),
    (X.pointSmallEtale xb.1).fiber.map g (liftPt xb w) = v

/-- Condition (1) passes to coarser neighbourhoods. -/
lemma LiftsAt.map {xb : FibPt f yb} {V V' : X.Etale} (t : V' ⟶ V)
    {v' : (X.pointSmallEtale xb.1).fiber.obj V'} (h : LiftsAt xb V' v') :
    LiftsAt xb V ((X.pointSmallEtale xb.1).fiber.map t v') := by
  obtain ⟨W, w, g, hg⟩ := h
  refine ⟨W, w, g ≫ t, ?_⟩
  rw [Functor.map_comp_apply, hg]

/-- **Affine refinement**: every étale neighbourhood is refined by one with underlying scheme
`Spec R`. -/
theorem exists_spec_refine (xb : Spec (.of Ω) ⟶ X) (V : X.Etale)
    (v : (X.pointSmallEtale xb).fiber.obj V) :
    ∃ (R : CommRingCat.{u}) (φ : Spec R ⟶ V.left) (hφ : Etale (φ ≫ V.hom))
      (v' : (X.pointSmallEtale xb).fiber.obj (etOf (φ ≫ V.hom) hφ)),
      (X.pointSmallEtale xb).fiber.map
        (MorphismProperty.Over.homMk φ rfl :
          etOf (φ ≫ V.hom) hφ ⟶ V) v' = v := by
  let v0 : CategoryTheory.Over.mk xb ⟶ (Scheme.Etale.forget X).obj V := v
  let p0 : Spec (.of Ω) := (default : PrimeSpectrum Ω)
  obtain ⟨R, φ, hφ, y, hy⟩ := Scheme.exists_Spec_apply_eq (v0.left p0)
  have hr : Set.range v0.left ⊆ Set.range φ := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum Ω) p p0]
    exact ⟨y, hy⟩
  let l : Spec (.of Ω) ⟶ Spec R := IsOpenImmersion.lift φ v0.left hr
  have hl : l ≫ φ = v0.left := IsOpenImmersion.lift_fac _ _ _
  let φ' : Spec R ⟶ V.left := φ
  have : IsOpenImmersion φ' := hφ
  have : Etale V.hom := V.prop
  refine ⟨R, φ', (inferInstance : Etale (φ' ≫ V.hom)), CategoryTheory.Over.homMk l (by
    change l ≫ φ ≫ V.hom = xb
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) hl).trans
      (CategoryTheory.Over.w v0))), CategoryTheory.Over.OverMorphism.ext hl⟩

/-- **Condition (1) reduces to affine neighbourhoods `Spec R ⟶ X`.** -/
theorem liftsAt_of_spec (xb : FibPt f yb)
    (H : ∀ (R : CommRingCat.{u}) (h : Spec R ⟶ X) (_ : Etale h)
      (v : (X.pointSmallEtale xb.1).fiber.obj (etOf h ‹_›)),
      LiftsAt xb (etOf h ‹_›) v)
    (V : X.Etale) (v : (X.pointSmallEtale xb.1).fiber.obj V) : LiftsAt xb V v := by
  obtain ⟨R, φ, hφ, v', hv'⟩ := exists_spec_refine xb.1 V v
  rw [← hv']
  exact LiftsAt.map _ (H R (φ ≫ V.hom) hφ v')

/-- **Closed immersions: the stalk comparison is an isomorphism once affine neighbourhoods
`Spec R ⟶ X` lift** (`isIso_stalkMap_closedImmersion_of_lift` with `liftsAt_of_spec`). -/
theorem isIso_stalkMap_closedImmersion_of_spec [IsClosedImmersion f] (A : Type*) [Category A]
    [HasColimitsOfSize.{u, u} A] (xb : FibPt f yb)
    (H : ∀ (R : CommRingCat.{u}) (h : Spec R ⟶ X) (_ : Etale h)
      (v : (X.pointSmallEtale xb.1).fiber.obj (etOf h ‹_›)), LiftsAt xb (etOf h ‹_›) v)
    (F : Sheaf X.smallEtaleTopology A) : IsIso (stalkMap A xb F) :=
  isIso_stalkMap_closedImmersion_of_lift A xb (fun V v => liftsAt_of_spec xb H V v) F

end Constructible

end StableAdams.EtaleHomotopyType
