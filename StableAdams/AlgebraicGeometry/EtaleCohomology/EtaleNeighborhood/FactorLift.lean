/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.SplitNeighborhoodScheme
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting étale neighbourhoods to the factor of a split stage (scheme form)

Let `f = Spec B ⟶ Spec A`, let `Ω` be algebraically closed with an `A`-compatible `B`-algebra
structure, and let `x̄ = Spec Ω ⟶ Spec B` be the corresponding geometric point over `ȳ`. For a split
stage `S`, let `Z_S` be the factor of `W_S ×_Y X` at the maximal ideal `pM` of `x̄`.

* `factorPt S`: the geometric point `Spec (facPt S)` of `Z_S`; **`stageInc_factorPt`**: it maps to
  the lifted point `(w_S, x̄)` of `W_S ×_Y X` (`liftPt`).
* **`exists_stageFac_lift`**: every étale neighbourhood `(V, v)` of `x̄` in `Spec B` receives a map
  `Z_T ⟶ V` of étale `Spec B`-schemes from the factor of a later split stage `T`, sending
  `factorPt T` to `v`. This is the scheme form of `exists_facLift`, through `exists_spec_refine` and the refinement to pointed standard étale `B`-neighbourhoods.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct CommRingCat

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

open Constructible

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]
  (B : Type u) [CommRing B] [Algebra A B] [Algebra B Ω] [IsScalarTower A B Ω]
  [Module.Finite A B] [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] [IsAlgClosed Ω]

variable {B}

lemma facPt_mk (S : SplitStage A Ω B) (x : S.N.P.Ring ⊗[A] B) :
    facPt S (facMk S x) = stagePt B S.N (ψB A Ω B) x := by
  change facShPt A Ω B (facShMk A Ω B (toShT B S.N x)) = _
  rw [facShPt_mk, extPt_toShT]

lemma specMap_facPt_comp (S : SplitStage A Ω B) :
    Spec.map (ofHom (facPt S).toRingHom) ≫ idemMap (.of (S.N.P.Ring ⊗[A] B)) S.e (pM A Ω B) =
      Spec.map (ofHom (stagePt B S.N (ψB A Ω B)).toRingHom) := by
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => facPt_mk S x)

/-- **The geometric point of the factor.** -/
def factorPt (S : SplitStage A Ω B) :
    ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).fiber.obj
      (stageFacEt B S (pM A Ω B)) :=
  CategoryTheory.Over.homMk (Spec.map (ofHom (facPt S).toRingHom)) (by
    change Spec.map (ofHom (facPt S).toRingHom) ≫
      idemMap (.of (S.N.P.Ring ⊗[A] B)) S.e (pM A Ω B) ≫ tensorMor B S.N = (fibPtOf B _).1
    rw [← Category.assoc, specMap_facPt_comp, tensorMor, ← Category.assoc, ← liftPt_stage_left]
    exact (liftPt (fibPtOf B (ψB A Ω B)) (stagePtEt S.N)).w)

/-- **The factor point lies over the lifted point.** -/
theorem stageInc_factorPt (S : SplitStage A Ω B) :
    ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).fiber.map
        (stageInc B S (pM A Ω B)) (factorPt S) =
      liftPt (fibPtOf B (ψB A Ω B)) (stagePtEt S.N) := by
  apply CategoryTheory.Over.OverMorphism.ext
  change Spec.map (ofHom (facPt S).toRingHom) ≫
    idemMap (.of (S.N.P.Ring ⊗[A] B)) S.e (pM A Ω B) ≫ (pullbackSpecIso A S.N.P.Ring B).inv = _
  rw [← Category.assoc, specMap_facPt_comp, liftPt_stage_left]

lemma specMor_fac (S : SplitStage A Ω B) :
    idemMap (.of (S.N.P.Ring ⊗[A] B)) S.e (pM A Ω B) ≫ tensorMor B S.N = specMor B (fac S) := by
  rw [tensorMor, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  rfl

/-- **Lifting étale neighbourhoods of `x̄` to the factor of a later split stage.** -/
theorem exists_stageFac_lift (S : SplitStage A Ω B) (V : (Spec (.of B)).Etale)
    (v : ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).fiber.obj V) :
    ∃ (T : SplitStage A Ω B) (_ : S ⟶ T) (g : stageFacEt B T (pM A Ω B) ⟶ V),
      ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).fiber.map g (factorPt T) = v := by
  obtain ⟨R, φ, hφ, v', hv'⟩ := exists_spec_refine (fibPtOf B (ψB A Ω B)).1 V v
  obtain ⟨ρ, hρ⟩ : ∃ ρ, Spec.map ρ = φ ≫ V.hom := ⟨Spec.preimage _, Spec.map_preimage _⟩
  let : Algebra B R := ρ.hom.toAlgebra
  have hEt : Algebra.Etale B R := by
    have : ρ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 (hρ ▸ hφ)
    exact RingHom.etale_algebraMap.1 this
  have hρ' : specMor B R = φ ≫ V.hom := hρ
  let v0 : CategoryTheory.Over.mk (fibPtOf B (ψB A Ω B)).1 ⟶
      (Scheme.Etale.forget _).obj (etOf (φ ≫ V.hom) hφ) := v'
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : R ⟶ CommRingCat.of Ω, Spec.map ψ' = v0.left :=
    ⟨_, Spec.map_preimage _⟩
  have hψB : ψ'.hom.comp (algebraMap B R) = algebraMap B Ω := by
    have hw : Spec.map ψ' ≫ Spec.map ρ = (fibPtOf B (ψB A Ω B)).1 := by
      rw [hρ, hψ']
      exact CategoryTheory.Over.w v0
    rw [← Spec.map_comp] at hw
    have := Spec.map_injective hw
    exact congrArg CommRingCat.Hom.hom this
  let χ : R →ₐ[B] Ω := { ψ'.hom with commutes' := fun b => congrArg (fun χ => χ b) hψB }
  obtain ⟨Q, w', hw'⟩ := exists_refine B Ω R χ
  obtain ⟨T, t, h, hh⟩ := exists_facLift S Q
  have hcond : (Spec.map (ofHom h.toRingHom) ≫ Spec.map (ofHom w'.toRingHom) ≫ φ) ≫ V.hom =
      idemMap (.of (T.N.P.Ring ⊗[A] B)) T.e (pM A Ω B) ≫ tensorMor B T.N := by
    rw [specMor_fac, Category.assoc, Category.assoc, ← hρ', specMap_comp_algebraMap,
      specMap_comp_algebraMap]
  let g : stageFacEt B T (pM A Ω B) ⟶ V :=
    MorphismProperty.Over.homMk (Spec.map (ofHom h.toRingHom) ≫ Spec.map (ofHom w'.toRingHom) ≫ φ)
      hcond
  refine ⟨T, t, g, ?_⟩
  rw [← hv']
  apply CategoryTheory.Over.OverMorphism.ext
  change Spec.map (ofHom (facPt T).toRingHom) ≫ Spec.map (ofHom h.toRingHom) ≫
    Spec.map (ofHom w'.toRingHom) ≫ φ = v0.left ≫ φ
  have e : Spec.map (ofHom (facPt T).toRingHom) ≫ Spec.map (ofHom h.toRingHom) ≫
      Spec.map (ofHom w'.toRingHom) = Spec.map ψ' := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    change facPt T (h (w' r)) = ψ'.hom r
    rw [hh, hw']
    rfl
  rw [← hψ', ← e]
  exact ((Category.assoc _ _ φ).trans (congrArg (Spec.map (ofHom (facPt T).toRingHom) ≫ ·)
    (Category.assoc _ _ φ))).symm

end StrictHenselization

end StableAdams.EtaleHomotopyType
