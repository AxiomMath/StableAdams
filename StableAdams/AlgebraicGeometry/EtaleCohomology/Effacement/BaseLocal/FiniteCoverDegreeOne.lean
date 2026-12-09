/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.ClosedStratumVanishing
public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
public import StableAdams.RingTheory.Henselian.StrictHenselization.EtaleNeighbourhood
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Henselian.StrictHenselization.SectionDescent
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.Affine
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base-local killing of degree-one classes on finite covers

Let `A` be a finitely generated `ℂ`-algebra, `B` a finite `A`-algebra and `X = Spec B`, viewed over `Spec A`.
Every class `c ∈ H¹(X^an; 𝔽_p)` dies after an étale base change `A → A'` around any prime `𝔭` of `A`: some prime
of `A'` lies over `𝔭`, and `c` pulls back to zero on `Spec (A' ⊗_A B)` (`exists_base_etale_kill_h1`).

This is degree-one killing for the coefficient `π_* 𝔽_p` on the base, in its finite-cover form. Its proof:

* `RDom.h1_killing` (unconditional Riemann existence) gives a finite étale surjection `W → X` killing `c`;
* `exists_stage_section_scheme` (from `exists_stage_section`, at a geometric point
  `Ω = \overline{κ(𝔭)}`) gives a section of `W` over `Spec (N ⊗_A B)` for a pointed étale neighbourhood `N`;
* so the pullback of `c` to `Spec (N ⊗_A B)` factors through `W`, and vanishes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.ConstCoh

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StrictHenselization StableAdams.EtaleHomotopyType.HigherKilling

section scheme

variable (A : Type) [CommRing A] (Ω : Type) [Field Ω] [Algebra A Ω] (B : Type) [CommRing B] [Algebra A B]

/-- **Scheme form of the stage section.** An étale surjection `W ⟶ Spec B` with `W` affine and `B` finite over
`A` has a section over `Spec (N ⊗_A B)` for some pointed étale neighbourhood `N`. -/
theorem exists_stage_section_scheme [IsSepClosed Ω] [CharZero Ω] [Module.Finite A B] {W : Scheme.{0}}
    [IsAffine W] (q : W ⟶ Spec (.of B)) [Etale q] [Surjective q] :
    ∃ (N : PtNbhd A Ω) (s : Spec (.of (N.P.Ring ⊗[A] B)) ⟶ W),
      s ≫ q = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)).toRingHom) := by
  let e := W.isoSpec
  let φ : CommRingCat.of B ⟶ Γ(W, ⊤) := Spec.preimage (e.inv ≫ q)
  have hφ : Spec.map φ = e.inv ≫ q := Spec.map_preimage _
  let _ : Algebra B Γ(W, ⊤) := φ.hom.toAlgebra
  have he : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  have : Algebra.Etale B Γ(W, ⊤) := RingHom.etale_algebraMap.1 (HasRingHomProperty.Spec_iff.mp he)
  have hs : Surjective (Spec.map (CommRingCat.ofHom (algebraMap B Γ(W, ⊤)))) := by
    change Surjective (Spec.map φ)
    rw [hφ]
    infer_instance
  obtain ⟨N, g, hg⟩ := exists_stage_section A Ω B Γ(W, ⊤) hs
  refine ⟨N, Spec.map (CommRingCat.ofHom g) ≫ e.inv, ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext hg

end scheme

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The base change `Spec (A' ⊗_A B) ⟶ Spec B` over `Spec ℂ`. -/
def bcHom (A' : Type) [CommRing A'] [Algebra A A'] (B : Type) [CommRing B] [Algebra A B] :
    algOver (A := A) (A' ⊗[A] B) ⟶ algOver (A := A) B :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := B)).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ ≫ specStr A = Spec.map _ ≫ specStr A
      rw [← Category.assoc, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      ext a
      exact (Algebra.TensorProduct.algebraMap_apply' a).symm)

lemma bcHom_left (A' : Type) [CommRing A'] [Algebra A A'] (B : Type) [CommRing B] [Algebra A B] :
    (bcHom A' B).left = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := B)).toRingHom) := rfl

variable {p : ℕ} [Fact p.Prime]

/-- **Base-local killing of degree-one classes on a finite cover.** -/
theorem exists_base_etale_kill_h1 [Algebra.FiniteType ℂ A] (B : Type) [CommRing B] [Algebra A B]
    [Module.Finite A B] (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj (algOver (A := A) B))) 1)
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (Q : Ideal A') (_ : Q.IsPrime),
      Q.comap (algebraMap A A') = 𝔭 ∧
        Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map (bcHom A' B))) 1 c = 0 := by
  let Ω := AlgebraicClosure 𝔭.ResidueField
  have : CharZero Ω := charZero_of_injective_ringHom
    (f := (algebraMap A Ω).comp (algebraMap ℂ A)) (RingHom.injective _)
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.2 inferInstance)
  have : LocallyOfFiniteType (specStr A) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.2 inferInstance)
  have : LocallyOfFiniteType (algOver (A := A) B).hom := by
    change LocallyOfFiniteType (Spec.map _ ≫ specStr A); infer_instance
  have : IsAffine (algOver (A := A) B).left := by change IsAffine (Spec _); infer_instance
  obtain ⟨W, g, hfin, het, hsurj, hk⟩ := RDom.h1_killing p (algOver (A := A) B) c
  have : IsAffine W.left := isAffine_of_isAffineHom g.left
  let q : W.left ⟶ Spec (.of B) := g.left
  have : Etale q := het
  have : Surjective q := hsurj
  obtain ⟨N, s, hs⟩ := exists_stage_section_scheme A Ω B (W := W.left) q
  let s' : algOver (A := A) (N.P.Ring ⊗[A] B) ⟶ W := Over.homMk s (by
    have hw : g.left ≫ (algOver (A := A) B).hom = W.hom := Over.w g
    calc s ≫ W.hom = s ≫ g.left ≫ (algOver (A := A) B).hom := by rw [hw]
      _ = (s ≫ q) ≫ (algOver (A := A) B).hom := (Category.assoc _ _ _).symm
      _ = _ := by rw [hs]; exact Over.w (bcHom N.P.Ring B))
  have hfac : s' ≫ g = bcHom N.P.Ring B := by
    ext1
    rw [Over.comp_left]
    exact hs
  refine ⟨N.P.Ring, inferInstance, inferInstance, inferInstance, RingHom.ker N.φ.toRingHom,
    RingHom.ker_isPrime _, ?_, ?_⟩
  · rw [RingHom.comap_ker]
    change RingHom.ker ((N.φ : N.P.Ring →+* Ω).comp (algebraMap A N.P.Ring)) = 𝔭
    rw [AlgHom.comp_algebraMap, IsScalarTower.algebraMap_eq A 𝔭.ResidueField Ω,
      RingHom.ker_comp_of_injective _ (algebraMap 𝔭.ResidueField Ω).injective, Ideal.ker_algebraMap_residueField]
  · rw [← hfac, Functor.map_comp, Functor.map_comp, Hmap_comp_apply, hk, map_zero]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
