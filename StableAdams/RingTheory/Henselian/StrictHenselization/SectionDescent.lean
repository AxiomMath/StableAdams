/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.FieldTheory.IsSepClosed
public import StableAdams.RingTheory.Henselian.StrictHenselization.Basic
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Morphisms.EtaleSectionFinite
import StableAdams.RingTheory.Henselian.StrictHenselization.StrictlyHenselian
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descent of sections from the strict henselization to a pointed étale neighbourhood

Let `A → Ω` be a geometric point and `Sh = Sh A Ω` the strict henselization (colimit of the pointed standard étale
neighbourhoods `N`). For an `A`-algebra `B`:

* `tensDiagram`, `tensCocone`: the diagram `N ↦ N ⊗_A B` and its cocone with point `Sh ⊗_A B`;
* **`isColimit_tensCocone`**: `Sh ⊗_A B = colim_N (N ⊗_A B)`. Each square `N → Sh`, `N ⊗ B → Sh ⊗ B` is a
  pushout, and the stages form a connected category (Mathlib's `isColimitOfIsPushoutOfIsConnected`);
* **`exists_stage_hom`**: a ring map `C → Sh ⊗_A B` under `B`, with `C` finitely presented over `B`, factors
  through some stage `N ⊗_A B`;
* **`exists_stage_section`**: let `B` be finite over `A`, `C` étale over `B` with `Spec C → Spec B` surjective,
  and `Ω` separably closed of characteristic zero. Then `C → N ⊗_A B` exists over `B` for some pointed étale
  neighbourhood `N`. The section exists over `Sh ⊗_A B` (`exists_section_of_finite`) and descends by
  `exists_stage_hom`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct CommRingCat AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StrictHenselization

attribute [local instance] IsFiltered.isConnected

variable (A : Type) [CommRing A] (Ω : Type) [Field Ω] [Algebra A Ω] (B : Type) [CommRing B] [Algebra A B]

variable {A Ω} in
/-- The stage map as an `A`-algebra map. -/
def toShₐ (N : PtNbhd A Ω) : N.P.Ring →ₐ[A] Sh A Ω :=
  { toSh N with commutes' := fun a => (algebraMap_eq N a).symm }

lemma toShₐ_apply {N : PtNbhd A Ω} (x : N.P.Ring) : toShₐ N x = toSh N x := rfl

/-- The diagram `N ↦ N ⊗_A B`. -/
def tensDiagram : PtNbhd A Ω ⥤ CommRingCat.{0} where
  obj N := .of (N.P.Ring ⊗[A] B)
  map f := ofHom (Algebra.TensorProduct.map f.u (AlgHom.id A B)).toRingHom
  map_id N := by
    apply CommRingCat.hom_ext
    rw [PtNbhd.id_u, Algebra.TensorProduct.map_id]
    rfl
  map_comp f g := by
    apply CommRingCat.hom_ext
    rw [PtNbhd.comp_u]
    change _ = ((Algebra.TensorProduct.map g.u (AlgHom.id A B)).comp
      (Algebra.TensorProduct.map f.u (AlgHom.id A B))).toRingHom
    rw [← Algebra.TensorProduct.map_comp]
    rfl

variable {A Ω B} in
/-- The stage map `N ⊗_A B → Sh ⊗_A B`. -/
def θ (N : PtNbhd A Ω) : N.P.Ring ⊗[A] B →ₐ[A] Sh A Ω ⊗[A] B :=
  Algebra.TensorProduct.map (toShₐ N) (AlgHom.id A B)

/-- The cocone with point `Sh ⊗_A B`. -/
def tensCocone : Cocone (tensDiagram A Ω B) where
  pt := .of (Sh A Ω ⊗[A] B)
  ι :=
    { app N := ofHom (θ N).toRingHom
      naturality {M N} f := by
        apply CommRingCat.hom_ext
        change ((θ (B := B) N).comp (Algebra.TensorProduct.map f.u (AlgHom.id A B))).toRingHom =
          (θ M).toRingHom
        have h : (toShₐ N).comp f.u = toShₐ M := AlgHom.ext fun x => toSh_map f x
        rw [θ, θ, ← Algebra.TensorProduct.map_comp, h, AlgHom.comp_id] }

/-- The inclusion `N → N ⊗_A B` as a natural transformation. -/
def inclNat : diagram A Ω ⟶ tensDiagram A Ω B where
  app N := ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := N.P.Ring) (B := B))
  naturality {M N} f := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun (x : M.P.Ring) => ?_
    change Algebra.TensorProduct.map f.u (AlgHom.id A B) (x ⊗ₜ 1) = f.u x ⊗ₜ 1
    rw [Algebra.TensorProduct.map_tmul, map_one]

lemma isPushout_stage (N : PtNbhd A Ω) :
    IsPushout ((colimit.cocone (diagram A Ω)).ι.app N) ((inclNat A Ω B).app N)
      (ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := Sh A Ω) (B := B)))
      ((tensCocone A Ω B).ι.app N) := by
  let _ : Algebra N.P.Ring (Sh A Ω) := (toSh N).toAlgebra
  have : IsScalarTower A N.P.Ring (Sh A Ω) :=
    IsScalarTower.of_algebraMap_eq fun a => algebraMap_eq N a
  let _ : Algebra (N.P.Ring ⊗[A] B) (Sh A Ω ⊗[A] B) := (θ N).toRingHom.toAlgebra
  have : IsScalarTower N.P.Ring (N.P.Ring ⊗[A] B) (Sh A Ω ⊗[A] B) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change _ = θ N (x ⊗ₜ 1)
      rw [θ, Algebra.TensorProduct.map_tmul, map_one]
      rfl
  have hP : Algebra.IsPushout N.P.Ring (Sh A Ω) (N.P.Ring ⊗[A] B) (Sh A Ω ⊗[A] B) :=
    Algebra.IsPushout.tensorProduct_tensorProduct A B N.P.Ring (Sh A Ω) (by
      ext b
      change θ N (1 ⊗ₜ b) = 1 ⊗ₜ b
      rw [θ, Algebra.TensorProduct.map_tmul, map_one]
      rfl)
  exact CommRingCat.isPushout_of_isPushout N.P.Ring (Sh A Ω) (N.P.Ring ⊗[A] B) (Sh A Ω ⊗[A] B)

/-- **`Sh ⊗_A B` is the colimit of the stages `N ⊗_A B`.** -/
def isColimit_tensCocone : IsColimit (tensCocone A Ω B) :=
  isColimitOfIsPushoutOfIsConnected (inclNat A Ω B) (colimit.cocone (diagram A Ω)) (tensCocone A Ω B)
    { hom := ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := Sh A Ω) (B := B))
      w := fun N => by
        apply CommRingCat.hom_ext
        refine RingHom.ext fun (x : N.P.Ring) => ?_
        change (toSh N x) ⊗ₜ[A] (1 : B) = θ N (x ⊗ₜ 1)
        rw [θ, Algebra.TensorProduct.map_tmul, map_one]
        rfl }
    (isPushout_stage A Ω B) (colimit.isColimit _)

/-- The inclusion of `B` in the stages. -/
def inclB : (Functor.const _).obj (CommRingCat.of B) ⟶ tensDiagram A Ω B where
  app N := ofHom (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)).toRingHom
  naturality {M N} f := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun (b : B) => ?_
    change (1 : N.P.Ring) ⊗ₜ[A] b = Algebra.TensorProduct.map f.u (AlgHom.id A B) (1 ⊗ₜ b)
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl

/-- **Maps out of finitely presented algebras into `Sh ⊗_A B` come from a stage.** -/
theorem exists_stage_hom (C : Type) [CommRing C] [Algebra B C] [Algebra.FinitePresentation B C]
    (σ : C →+* Sh A Ω ⊗[A] B)
    (hσ : σ.comp (algebraMap B C) = (Algebra.TensorProduct.includeRight (R := A) (A := Sh A Ω)).toRingHom) :
    ∃ (N : PtNbhd A Ω) (g : C →+* N.P.Ring ⊗[A] B),
      g.comp (algebraMap B C) = (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring)).toRingHom ∧
        (θ N).toRingHom.comp g = σ := by
  have hf : (CommRingCat.ofHom (algebraMap B C)).hom.FinitePresentation :=
    RingHom.finitePresentation_algebraMap.2 inferInstance
  obtain ⟨N, g', h1, h2⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    (CommRingCat.of B) (tensDiagram A Ω B) (inclB A Ω B) (CommRingCat.ofHom (algebraMap B C))
    (tensCocone A Ω B) (isColimit_tensCocone A Ω B) hf (CommRingCat.ofHom σ) (fun N => by
      apply CommRingCat.hom_ext
      refine RingHom.ext fun (b : B) => ?_
      change σ (algebraMap B C b) = θ N (1 ⊗ₜ b)
      rw [← RingHom.comp_apply, hσ, θ, Algebra.TensorProduct.map_tmul, map_one]
      rfl)
  refine ⟨N, g'.hom, congrArg CommRingCat.Hom.hom h1, ?_⟩
  exact (congrArg CommRingCat.Hom.hom h2).symm

variable {A Ω} in
/-- The residue field of `Sh A Ω` has characteristic zero when `Ω` has. -/
lemma charZero_residueField_sh [CharZero Ω] : CharZero (IsLocalRing.ResidueField (Sh A Ω)) :=
  ⟨fun m n h => by
    have := congrArg (IsLocalRing.ResidueField.lift (Φ (A := A) (Ω := Ω))) h
    simpa using this⟩

/-- **Sections of étale surjections over a finite algebra descend to a pointed étale neighbourhood.** Let
`B` be finite over `A`, `C` étale over `B` with `Spec C → Spec B` surjective, and `Ω` separably closed of
characteristic zero. Then for some pointed étale neighbourhood `N` of `A → Ω` there is a `B`-algebra map
`C → N ⊗_A B`. -/
theorem exists_stage_section [IsSepClosed Ω] [CharZero Ω] [Module.Finite A B] (C : Type) [CommRing C]
    [Algebra B C] [Algebra.Etale B C] (hs : Surjective (Spec.map (CommRingCat.ofHom (algebraMap B C)))) :
    ∃ (N : PtNbhd A Ω) (g : C →+* N.P.Ring ⊗[A] B),
      g.comp (algebraMap B C) = (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring)).toRingHom := by
  have : CharZero (IsLocalRing.ResidueField (Sh A Ω)) := charZero_residueField_sh
  have : IsSepClosed (IsLocalRing.ResidueField (Sh A Ω)) := isSepClosed_residueField (A := A) (Ω := Ω)
  let j : Spec (.of (Sh A Ω ⊗[A] B)) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := Sh A Ω)).toRingHom)
  let q : Spec (.of C) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B C))
  have : Etale q := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.2 inferInstance)
  obtain ⟨r, hr⟩ := exists_section_of_finite (R := Sh A Ω) (Sh A Ω ⊗[A] B) (pullback.fst j q)
  let t : Spec (.of (Sh A Ω ⊗[A] B)) ⟶ Spec (.of C) := r ≫ pullback.snd j q
  let σ : CommRingCat.of C ⟶ CommRingCat.of (Sh A Ω ⊗[A] B) := Spec.preimage t
  have hσ : CommRingCat.ofHom (algebraMap B C) ≫ σ =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := Sh A Ω)).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    change t ≫ q = j
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hr, Category.id_comp]
  obtain ⟨N, g, hg, -⟩ := exists_stage_hom A Ω B C σ.hom (congrArg CommRingCat.Hom.hom hσ)
  exact ⟨N, g, hg⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
