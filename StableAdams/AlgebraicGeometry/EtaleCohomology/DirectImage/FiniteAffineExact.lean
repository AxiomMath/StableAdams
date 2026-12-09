/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.HigherDirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.SplitNeighborhoodScheme
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.FiniteAffineStalk
import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.Basic
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of finite affine direct images

Let `B` be a finite `A`-algebra and `f = Spec B ⟶ Spec A`.

* `epi_piMap_addCommGrp`: products of epimorphisms of abelian groups are epimorphisms;
* **`epi_stalk_directImage_finite`**: `f_*` turns epimorphisms of abelian étale sheaves into
  epimorphisms on stalks at every geometric point `Spec φ` with algebraically closed `Ω`. By the
  stalk formula and its naturality (`stalkComp_naturality`), the stalk map is a
  product of stalk maps of the original epimorphism;
* `acPt s`: the geometric point `Spec (algebraic closure of κ(s)) ⟶ Spec A` at a point `s`. These
  points cover `Spec A` (`acPt_default`, `acPt_cover`), so they form a **conservative family**
  (Mathlib `Scheme.isConservative_pointSmallEtale`);
* **`preservesEpimorphisms_directImage_finite`**, **`preservesHomology_directImage_finite`**: `f_*`
  is exact.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct CommRingCat
  GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

open Constructible

/-- Products of epimorphisms of abelian groups are epimorphisms. -/
theorem epi_piMap_addCommGrp {J : Type u} {X Y : J → AddCommGrpCat.{u}} (h : ∀ j, X j ⟶ Y j)
    [∀ j, Epi (h j)] : Epi (Limits.Pi.map h) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro q
  choose p hp using fun j => (AddCommGrpCat.epi_iff_surjective (h j)).1 inferInstance
    (Pi.π Y j q)
  refine ⟨(Limits.Concrete.productEquiv X).symm p,
    (Limits.Concrete.productEquiv Y).injective (funext fun j => ?_)⟩
  rw [Limits.Concrete.productEquiv_apply_apply, Limits.Concrete.productEquiv_apply_apply,
    ← ConcreteCategory.comp_apply, Limits.Pi.map_π, ConcreteCategory.comp_apply,
    Limits.Concrete.productEquiv_symm_apply_π, hp]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

/-- **`f_*` is stalkwise surjective on epimorphisms at algebraically closed points.** -/
theorem epi_stalk_directImage_finite {G G' : Sheaf (Spec (.of B)).smallEtaleTopology
    AddCommGrpCat.{u}} (g : G ⟶ G') [Epi g] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (φ : CommRingCat.of A ⟶ CommRingCat.of Ω) :
    Epi (((Spec (.of A)).pointSmallEtale (Spec.map φ)).sheafFiber.map
      ((directImage (specMor A B) AddCommGrpCat.{u}).map g)) := by
  let _i : Algebra A Ω := φ.hom.toAlgebra
  change Epi (((Spec (.of A)).pointSmallEtale (specMor A Ω)).sheafFiber.map
    ((directImage (specMor A B) AddCommGrpCat.{u}).map g))
  have : IsIso (stalkComp AddCommGrpCat.{u} (f := specMor A B) (specMor A Ω) G) :=
    isIso_stalkComp_finite B G
  have : IsIso (stalkComp AddCommGrpCat.{u} (f := specMor A B) (specMor A Ω) G') :=
    isIso_stalkComp_finite B G'
  have nat := stalkComp_naturality AddCommGrpCat.{u} (f := specMor A B) (yb := specMor A Ω) g
  have e := (IsIso.eq_comp_inv _).2 nat
  rw [e]
  have : ∀ xb : FibPt (specMor A B) (specMor A Ω),
      Epi (((Spec (.of B)).pointSmallEtale xb.1).sheafFiber.map g) := fun _ =>
    Functor.map_epi _ g
  have := epi_piMap_addCommGrp
    (fun xb : FibPt (specMor A B) (specMor A Ω) =>
      ((Spec (.of B)).pointSmallEtale xb.1).sheafFiber.map g)
  infer_instance

/-- The algebraically closed geometric point at `s`. -/
abbrev acPt (s : PrimeSpectrum A) :
    Spec (.of (AlgebraicClosure s.asIdeal.ResidueField)) ⟶ Spec (.of A) :=
  Spec.map (ofHom ((algebraMap s.asIdeal.ResidueField (AlgebraicClosure s.asIdeal.ResidueField)).comp
    (algebraMap A s.asIdeal.ResidueField)))

omit [Module.Finite A B] in
lemma acPt_default (s : PrimeSpectrum A) (x : Spec (.of (AlgebraicClosure s.asIdeal.ResidueField))) :
    acPt s x = s := by
  let x' : PrimeSpectrum (AlgebraicClosure s.asIdeal.ResidueField) := x
  apply PrimeSpectrum.ext
  change Ideal.comap _ x'.asIdeal = s.asIdeal
  rw [@Ideal.eq_bot_of_prime _ _ x'.asIdeal x'.isPrime]
  ext y
  rw [Ideal.mem_comap, Ideal.mem_bot]
  change (algebraMap s.asIdeal.ResidueField (AlgebraicClosure s.asIdeal.ResidueField))
    (algebraMap A s.asIdeal.ResidueField y) = 0 ↔ _
  rw [map_eq_zero_iff _ (algebraMap s.asIdeal.ResidueField _).injective,
    Ideal.algebraMap_residueField_eq_zero]

omit [Module.Finite A B] in
lemma acPt_cover : ⋃ s : PrimeSpectrum A, Set.range (acPt s) = Set.univ := by
  ext s
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨s, default, acPt_default s _⟩

/-- **`f_*` preserves epimorphisms** for finite `f = Spec B ⟶ Spec A`. -/
instance preservesEpimorphisms_directImage_finite :
    (directImage (specMor A B) AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {G G'} g _ := by
    have h := (Scheme.isConservative_pointSmallEtale (fun s : PrimeSpectrum A => acPt s)
      acPt_cover).jointlyReflectEpimorphisms AddCommGrpCat.{u}
    refine @JointlyReflectEpimorphisms.epi _ _ _ _ _ _ h _ _
      ((directImage (specMor A B) _).map g) ?_
    intro Φ
    rcases Φ with ⟨_, ⟨s⟩⟩
    exact epi_stalk_directImage_finite g _

/-- **`f_*` is exact** for finite `f = Spec B ⟶ Spec A`. -/
instance preservesHomology_directImage_finite :
    (directImage (specMor A B) AddCommGrpCat.{u}).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

end StrictHenselization

end StableAdams.EtaleHomotopyType
