/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.AffineReduction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.QuotientLift

@[expose] public section

/-!
# Lifting étale neighbourhoods along affine closed immersions

Let `A ⟶ Ā` be surjective and `i = Spec Ā ⟶ Spec A` the corresponding closed immersion.

* **`liftsAt_specClosed`**: every affine étale neighbourhood `Spec R ⟶ Spec Ā` of a geometric
  point lifts. The neighbourhood is `Spec` of an étale `Ā`-algebra (`HasRingHomProperty.Spec_iff`),
  and `exists_spec_lift` applies.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology CommRingCat

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {A Ab : Type u} [CommRing A] [CommRing Ab] [Algebra A Ab]

/-- The closed immersion `Spec Ā ⟶ Spec A`. -/
abbrev specClosed (A Ab : Type u) [CommRing A] [CommRing Ab] [Algebra A Ab] :
    Spec (.of Ab) ⟶ Spec (.of A) :=
  Spec.map (ofHom (algebraMap A Ab))

/-- **Affine étale neighbourhoods lift along `Spec Ā ⟶ Spec A`.** -/
theorem liftsAt_specClosed (hsurj : Function.Surjective (algebraMap A Ab)) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] {yb : Spec (.of Ω) ⟶ Spec (.of A)}
    (xb : FibPt (specClosed A Ab) yb) (R : CommRingCat.{u}) (h : Spec R ⟶ Spec (.of Ab))
    (hh : Etale h) (v : ((Spec (.of Ab)).pointSmallEtale xb.1).fiber.obj (etOf h hh)) :
    LiftsAt xb (etOf h hh) v := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = h := ⟨Spec.preimage h, Spec.map_preimage h⟩
  let : Algebra Ab R := φ.hom.toAlgebra
  have hEt : Algebra.Etale Ab R := by
    have : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hh
    exact RingHom.etale_algebraMap.1 this
  let v0 : CategoryTheory.Over.mk xb.1 ⟶ (Scheme.Etale.forget _).obj (etOf (Spec.map φ) hh) := v
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R ⟶ CommRingCat.of Ω, Spec.map ψ = v0.left :=
    ⟨_, Spec.map_preimage _⟩
  obtain ⟨B, _, _, hB, χ, g, h1, h2, h3⟩ := StandardEtalePair.exists_spec_lift hsurj (S := R) ψ.hom
  have hx : xb.1 = Spec.map (ofHom (ψ.hom.comp (algebraMap Ab R))) := by
    have hw : v0.left ≫ Spec.map φ = xb.1 := CategoryTheory.Over.w v0
    exact hw.symm.trans ((congrArg (· ≫ Spec.map φ) hψ.symm).trans (Spec.map_comp φ ψ).symm)
  have e : ofHom (algebraMap A B) ≫ ofHom χ =
      ofHom (algebraMap A Ab) ≫ ofHom (ψ.hom.comp (algebraMap Ab R)) := by
    ext a
    exact congrArg (fun ρ : A →+* Ω => ρ a) h1
  have hcond : Spec.map (ofHom χ) ≫ Spec.map (ofHom (algebraMap A B)) =
      Spec.map (ofHom (ψ.hom.comp (algebraMap Ab R))) ≫ Spec.map (ofHom (algebraMap A Ab)) := by
    rw [← Spec.map_comp, e, Spec.map_comp]
  have hBet : Etale (Spec.map (ofHom (algebraMap A B))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 hB)
  let W : (Spec (.of A)).Etale := etOf (Spec.map (ofHom (algebraMap A B))) hBet
  let w : ((Spec (.of A)).pointSmallEtale yb).fiber.obj W :=
    CategoryTheory.Over.homMk (Spec.map (ofHom χ)) (by
      change Spec.map (ofHom χ) ≫ Spec.map (ofHom (algebraMap A B)) = yb
      rw [hcond, ← hx]
      exact xb.2)
  let g' : (etPull (specClosed A Ab)).obj W ⟶ etOf (Spec.map φ) hh :=
    MorphismProperty.Over.homMk g h2
  refine ⟨W, w, g', CategoryTheory.Over.OverMorphism.ext ?_⟩
  change (liftPt xb w).left ≫ g = v0.left
  have hl : (liftPt xb w).left = pullback.lift _ _ hcond := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans (hx.trans (pullback.lift_snd _ _ _).symm)
  exact (congrArg (· ≫ g) hl).trans ((h3 hcond).trans hψ)

end Constructible

end StableAdams.EtaleHomotopyType
