/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.EtaleRestriction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.HigherDirectImage
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.FiniteAffineExact
import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.Basic
import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.FactorGerm
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale base change of direct images and exactness of all finite direct images

Let
```
V --j'--> X
|f'       |f
U --j---> Y
```
be a pullback square of schemes with `j` (hence `j'`) étale.

* `bcNatIso sq : etPull f' ⋙ etMap j' ≅ etMap j ⋙ etPull f`, from pasting the pullback squares
  `W ×_U V`, `V ×_Y X`;
* **`bcIso sq A : directImage f ⋙ restrict j ≅ restrict j' ⋙ directImage f'`**: restriction
  along `j` commutes with direct image (étale base change, at the level of sheaves);
* **`epi_stalk_directImage_of_pullback`**: if `f'_*` preserves epimorphisms, then for every
  epimorphism `h` of abelian étale sheaves on `X` and every geometric point `ū` of `U`, the stalk of
  `f_* h` at `j ∘ ū` is an epimorphism (`restrictStalkIso`, `bcIso`).

Consequences, with `preservesEpimorphisms_directImage_finite` for `Spec B ⟶ Spec A`:

* `preservesEpimorphisms_directImage_affine_finite`: `f_*` preserves epimorphisms for every finite
  `f` between affine schemes (`Scheme.isoSpec`);
* **`preservesEpimorphisms_directImage_isFinite`**: the same for **every finite morphism** of
  schemes (affine opens of `Y`, `f ∣_ U`, `isPullback_morphismRestrict`, and Mathlib's
  conservative family of étale points);
* **`preservesHomology_directImage_isFinite`**: finite `f_*` is exact.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology CommRingCat

namespace StableAdams.EtaleHomotopyType

namespace Constructible

open StrictHenselization

variable {X Y U V : Scheme.{u}} {f : X ⟶ Y} {j : U ⟶ Y} [Etale j] {j' : V ⟶ X} [Etale j']
  {f' : V ⟶ U}

omit [Etale j] [Etale j'] in
/-- The pasted square at an étale `U`-scheme `W`. -/
lemma isPullback_paste (sq : IsPullback j' f' f j) (W : U.Etale) :
    IsPullback (pullback.fst W.hom f') (pullback.snd W.hom f' ≫ j') (W.hom ≫ j) f :=
  ((IsPullback.of_hasPullback W.hom f').flip.paste_horiz sq).flip

/-- The base-change isomorphism at one object. -/
def bcObjIso (sq : IsPullback j' f' f j) (W : U.Etale) :
    (etMap j').obj ((etPull f').obj W) ≅ (etPull f).obj ((etMap j).obj W) where
  hom := MorphismProperty.Over.homMk (isPullback_paste sq W).isoPullback.hom
    ((isPullback_paste sq W).isoPullback_hom_snd)
  inv := MorphismProperty.Over.homMk (isPullback_paste sq W).isoPullback.inv
    ((isPullback_paste sq W).isoPullback_inv_snd)
  hom_inv_id := by
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    exact (isPullback_paste sq W).isoPullback.hom_inv_id
  inv_hom_id := by
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    exact (isPullback_paste sq W).isoPullback.inv_hom_id

/-- **The base-change isomorphism of étale sites.** -/
def bcNatIso (sq : IsPullback j' f' f j) : etPull f' ⋙ etMap j' ≅ etMap j ⋙ etPull f :=
  NatIso.ofComponents (bcObjIso sq) fun {W₁ W₂} a => by
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    change ((etPull f').map a).left ≫ (isPullback_paste sq W₂).isoPullback.hom =
      (isPullback_paste sq W₁).isoPullback.hom ≫ ((etPull f).map ((etMap j).map a)).left
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (isPullback_paste sq W₂).isoPullback_hom_fst).trans ?_
      refine (etPull_map_fst f' a).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (etPull_map_fst f ((etMap j).map a)).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ a.left) (isPullback_paste sq W₁).isoPullback_hom_fst.symm
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (isPullback_paste sq W₂).isoPullback_hom_snd).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ j') (etPull_map_snd f' a)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (etPull_map_snd f ((etMap j).map a)).symm)
      exact (isPullback_paste sq W₁).isoPullback_hom_snd.symm

variable (A : Type*) [Category A]

/-- **Étale base change for direct images**: `j^* f_* ≅ f'_* j'^*`. -/
def bcIso (sq : IsPullback j' f' f j) :
    directImage f A ⋙ restrict j A ≅ restrict j' A ⋙ directImage f' A := by
  haveI := Functor.isContinuous_comp (etMap j) (etPull f) U.smallEtaleTopology
    Y.smallEtaleTopology X.smallEtaleTopology
  haveI := Functor.isContinuous_comp (etPull f') (etMap j') U.smallEtaleTopology
    V.smallEtaleTopology X.smallEtaleTopology
  exact Functor.sheafPushforwardContinuousIso (bcNatIso sq).symm A U.smallEtaleTopology
    X.smallEtaleTopology

/-- **Stalks of a direct image are computed after étale base change.** -/
theorem epi_stalk_directImage_of_pullback (sq : IsPullback j' f' f j)
    [(directImage f' AddCommGrpCat.{u}).PreservesEpimorphisms]
    {G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (h : G ⟶ G') [Epi h] {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (ub : Spec (.of Ω) ⟶ U) :
    Epi ((Y.pointSmallEtale (ub ≫ j)).sheafFiber.map ((directImage f AddCommGrpCat.{u}).map h)) := by
  have : (restrict j' AddCommGrpCat.{u}).IsLeftAdjoint :=
    (restrictAdj j' AddCommGrpCat.{u}).isLeftAdjoint
  have : (restrict j' AddCommGrpCat.{u}).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_isLeftAdjoint _
  have he : Epi ((restrict j' AddCommGrpCat.{u}).map h) := Functor.map_epi _ h
  have h1 : Epi ((restrict j' AddCommGrpCat.{u} ⋙ directImage f' AddCommGrpCat.{u}).map h) :=
    Functor.map_epi (directImage f' AddCommGrpCat.{u}) ((restrict j' AddCommGrpCat.{u}).map h)
  have h2 : Epi ((directImage f AddCommGrpCat.{u} ⋙ restrict j AddCommGrpCat.{u}).map h) := by
    rw [← NatIso.naturality_2 (bcIso AddCommGrpCat.{u} sq) h]
    haveI : Epi ((restrict j' AddCommGrpCat.{u} ⋙ directImage f' AddCommGrpCat.{u}).map h ≫
        (bcIso AddCommGrpCat.{u} sq).inv.app G') := epi_comp _ _
    exact epi_comp _ _
  have h3 : Epi ((restrict j AddCommGrpCat.{u} ⋙ (U.pointSmallEtale ub).sheafFiber).map
      ((directImage f AddCommGrpCat.{u}).map h)) :=
    (inferInstance : Epi ((U.pointSmallEtale ub).sheafFiber.map
      ((directImage f AddCommGrpCat.{u} ⋙ restrict j AddCommGrpCat.{u}).map h)))
  rw [← NatIso.naturality_2 (restrictStalkIso j (A := AddCommGrpCat.{u}) ub)]
  infer_instance

/-- **Finite direct images between affine schemes preserve epimorphisms.** -/
theorem preservesEpimorphisms_directImage_affine_finite {X Y : Scheme.{u}} [IsAffine X]
    [IsAffine Y] (f : X ⟶ Y) [IsFinite f] :
    (directImage f AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {G G'} h _ := by
    let _i : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    have : Module.Finite Γ(Y, ⊤) Γ(X, ⊤) := f.finite_appTop
    have : (directImage (Spec.map f.appTop) AddCommGrpCat.{u}).PreservesEpimorphisms :=
      preservesEpimorphisms_directImage_finite (A := Γ(Y, ⊤)) (B := Γ(X, ⊤))
    have sq : IsPullback X.isoSpec.inv (Spec.map f.appTop) f Y.isoSpec.inv :=
      IsPullback.of_horiz_isIso ⟨(Scheme.isoSpec_inv_naturality f).symm⟩
    have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectEpimorphisms
      AddCommGrpCat.{u}
    refine @JointlyReflectEpimorphisms.epi _ _ _ _ _ _ hc _ _ ((directImage f _).map h) ?_
    intro Φ
    rcases Φ with ⟨_, ⟨s⟩⟩
    set yb := (Scheme.SpecToEquivOfField (SeparableClosure (Y.residueField s)) Y).symm
      ⟨s, CommRingCat.ofHom (algebraMap (Y.residueField s) _)⟩ with hyb
    have := epi_stalk_directImage_of_pullback sq h (yb ≫ Y.isoSpec.hom)
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

/-- **Every finite direct image preserves epimorphisms.** -/
instance preservesEpimorphisms_directImage_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] :
    (directImage f AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {G G'} h _ := by
    have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectEpimorphisms
      AddCommGrpCat.{u}
    refine @JointlyReflectEpimorphisms.epi _ _ _ _ _ _ hc _ _ ((directImage f _).map h) ?_
    intro Φ
    rcases Φ with ⟨_, ⟨s⟩⟩
    set yb := (Scheme.SpecToEquivOfField (SeparableClosure (Y.residueField s)) Y).symm
      ⟨s, CommRingCat.ofHom (algebraMap (Y.residueField s) _)⟩ with hyb
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
      (x := yb (default : Spec (.of (SeparableClosure (Y.residueField s))))) (U := ⊤) trivial
    have hr : Set.range yb ⊆ Set.range U.ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      obtain rfl := Subsingleton.elim p default
      exact SetLike.mem_coe.mpr hyU
    let ub := IsOpenImmersion.lift U.ι yb hr
    have hub : ub ≫ U.ι = yb := IsOpenImmersion.lift_fac _ _ _
    have : IsAffine U := hU
    have : IsAffine (f ⁻¹ᵁ U) := hU.preimage f
    have : (directImage (f ∣_ U) AddCommGrpCat.{u}).PreservesEpimorphisms :=
      preservesEpimorphisms_directImage_affine_finite (f ∣_ U)
    have := epi_stalk_directImage_of_pullback (isPullback_morphismRestrict f U).flip h ub
    rwa [hub] at this

/-- **Finite direct images are exact.** -/
instance preservesHomology_directImage_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] :
    (directImage f AddCommGrpCat.{u}).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

end Constructible

end StableAdams.EtaleHomotopyType
