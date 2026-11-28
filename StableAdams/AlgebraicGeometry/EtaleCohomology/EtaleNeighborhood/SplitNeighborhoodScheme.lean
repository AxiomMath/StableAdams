/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.SplitNeighborhood
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.DisjointCover
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Split stages as étale neighbourhoods of schemes

Let `f = Spec B ⟶ Spec A` for an `A`-algebra `B`, and let `ȳ = Spec Ω ⟶ Spec A` be the geometric
point of an `A`-algebra structure on a field `Ω`.

* `stageEt N`, `stagePtEt N`: a pointed standard étale neighbourhood `N` of `A → Ω` is an étale
  neighbourhood `(Spec N.P.Ring, Spec N.φ)` of `ȳ`; `stageHom`, `stageHom_pt`: functoriality.
* **`exists_stage_map`**: every étale neighbourhood of `ȳ` is dominated by a stage.
  **`exists_splitStage_map`**: for `B` finite, it is dominated by a split stage.
* `tensorIso N`: `Spec (N.P.Ring ⊗[A] B) ≅ (Spec N.P.Ring) ×_{Spec A} Spec B` as étale
  `Spec B`-schemes (`pullbackSpecIso`).
* `stageInc S M`: the factor `Spec ((N.P.Ring ⊗[A] B) ⧸ (1 - e_M))` of a split stage, mapping to
  `W ×_Y X` for `W = stageEt S.N`. **`isDisjointCover_stage`**: these factors form a disjoint cover, so sections of an abelian étale sheaf on `W ×_Y X` are the products of sections on
  the factors.
* `fibPtOf ψ`: the geometric point of `Spec B` of an `A`-algebra map `ψ : B → Ω`, over `ȳ`.
  `liftPt_stage_left`: the lifted geometric point `(w, Spec ψ)` of `W ×_Y X` (`liftPt`) is
  `Spec (stagePt ψ)`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct CommRingCat

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

open Constructible

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω] [IsSepClosed Ω]

/-- `Spec` of an algebra map. -/
abbrev specMor (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (ofHom (algebraMap A B))

omit [IsSepClosed Ω] in
lemma etale_specMor (N : PtNbhd A Ω) : Etale (specMor A N.P.Ring) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance)

/-- **A pointed standard étale neighbourhood as an étale neighbourhood of `ȳ`.** -/
abbrev stageEt (N : PtNbhd A Ω) : (Spec (.of A)).Etale := etOf (specMor A N.P.Ring) (etale_specMor N)

lemma specMap_comp_algebraMap {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (g : S →ₐ[R] T) :
    Spec.map (ofHom g.toRingHom) ≫ specMor R S = specMor R T := by
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact g.commutes a

/-- The point of a stage. -/
def stagePtEt (N : PtNbhd A Ω) :
    ((Spec (.of A)).pointSmallEtale (specMor A Ω)).fiber.obj (stageEt N) :=
  CategoryTheory.Over.homMk (Spec.map (ofHom N.φ.toRingHom)) (specMap_comp_algebraMap N.φ)

/-- The scheme map of a map of stages. -/
def stageHom {N L : PtNbhd A Ω} (g : N ⟶ L) : stageEt L ⟶ stageEt N :=
  MorphismProperty.Over.homMk (Spec.map (ofHom g.u.toRingHom)) (specMap_comp_algebraMap g.u)

lemma stageHom_pt {N L : PtNbhd A Ω} (g : N ⟶ L) :
    ((Spec (.of A)).pointSmallEtale (specMor A Ω)).fiber.map (stageHom g) (stagePtEt L) =
      stagePtEt N := by
  apply CategoryTheory.Over.OverMorphism.ext
  change Spec.map (ofHom L.φ.toRingHom) ≫ Spec.map (ofHom g.u.toRingHom) =
    Spec.map (ofHom N.φ.toRingHom)
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact g.comm x

/-- **Every étale neighbourhood of `ȳ` is dominated by a stage.** -/
theorem exists_stage_map (W : (Spec (.of A)).Etale)
    (w : ((Spec (.of A)).pointSmallEtale (specMor A Ω)).fiber.obj W) :
    ∃ (N : PtNbhd A Ω) (t : stageEt N ⟶ W),
      ((Spec (.of A)).pointSmallEtale (specMor A Ω)).fiber.map t (stagePtEt N) = w := by
  obtain ⟨R, φ, hφ, v', hv'⟩ := exists_spec_refine (specMor A Ω) W w
  obtain ⟨ρ, hρ⟩ : ∃ ρ, Spec.map ρ = φ ≫ W.hom := ⟨Spec.preimage _, Spec.map_preimage _⟩
  let : Algebra A R := ρ.hom.toAlgebra
  have hEt : Algebra.Etale A R := by
    have : ρ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 (hρ ▸ hφ)
    exact RingHom.etale_algebraMap.1 this
  let v0 : CategoryTheory.Over.mk (specMor A Ω) ⟶
      (Scheme.Etale.forget _).obj (etOf (φ ≫ W.hom) hφ) := v'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R ⟶ CommRingCat.of Ω, Spec.map ψ = v0.left :=
    ⟨_, Spec.map_preimage _⟩
  have hψA : ψ.hom.comp (algebraMap A R) = algebraMap A Ω := by
    have hw : Spec.map ψ ≫ Spec.map ρ = specMor A Ω := by
      rw [hρ, hψ]
      exact CategoryTheory.Over.w v0
    rw [← Spec.map_comp] at hw
    have := Spec.map_injective hw
    exact congrArg CommRingCat.Hom.hom this
  let ψA : R →ₐ[A] Ω := { ψ.hom with commutes' := fun a => congrArg (fun χ => χ a) hψA }
  obtain ⟨N, w', hw'⟩ := exists_refine A Ω R ψA
  have hρ' : specMor A R = φ ≫ W.hom := hρ
  let t : stageEt N ⟶ W :=
    MorphismProperty.Over.homMk (Spec.map (ofHom w'.toRingHom) ≫ φ) (by
      change (Spec.map (ofHom w'.toRingHom) ≫ φ) ≫ W.hom = specMor A N.P.Ring
      rw [Category.assoc, ← hρ', specMap_comp_algebraMap])
  refine ⟨N, t, ?_⟩
  rw [← hv']
  apply CategoryTheory.Over.OverMorphism.ext
  change Spec.map (ofHom N.φ.toRingHom) ≫ Spec.map (ofHom w'.toRingHom) ≫ φ = v0.left ≫ φ
  rw [← Category.assoc, ← Spec.map_comp, ← hψ]
  congr 2
  ext r
  exact hw' r

section Split

variable (B : Type u) [CommRing B] [Algebra A B] [Module.Finite A B]
  [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))]

/-- **Every étale neighbourhood of `ȳ` is dominated by a split stage.** -/
theorem exists_splitStage_map (W : (Spec (.of A)).Etale)
    (w : ((Spec (.of A)).pointSmallEtale (specMor A Ω)).fiber.obj W) :
    ∃ (S : SplitStage A Ω B) (t : stageEt S.N ⟶ W),
      ((Spec (.of A)).pointSmallEtale (specMor A Ω)).fiber.map t (stagePtEt S.N) = w := by
  obtain ⟨N, t, ht⟩ := exists_stage_map W w
  obtain ⟨S₀⟩ := SplitStage.nonempty (A := A) (Ω := Ω) B
  obtain ⟨L, g₁, g₂, -⟩ := IsFilteredOrEmpty.cocone_objs N S₀.N
  refine ⟨S₀.map g₂, stageHom g₁ ≫ t, ?_⟩
  rw [Functor.map_comp_apply]
  change ((Spec (.of A)).pointSmallEtale (specMor A Ω)).fiber.map t
    (((Spec (.of A)).pointSmallEtale (specMor A Ω)).fiber.map (stageHom g₁) (stagePtEt L)) = w
  rw [stageHom_pt, ht]

end Split

variable (B : Type u) [CommRing B] [Algebra A B]

/-- The structure map `Spec (N.P.Ring ⊗[A] B) ⟶ Spec B`. -/
abbrev tensorMor (N : PtNbhd A Ω) : Spec (.of (N.P.Ring ⊗[A] B)) ⟶ Spec (.of B) :=
  (pullbackSpecIso A N.P.Ring B).inv ≫ pullback.snd _ _

omit [IsSepClosed Ω] in
lemma etale_tensorMor (N : PtNbhd A Ω) : Etale (tensorMor B N) := by
  have := etale_specMor N
  have : Etale (pullback.snd (specMor A N.P.Ring) (specMor A B)) := inferInstance
  exact inferInstance

/-- `Spec (N.P.Ring ⊗[A] B)` as an étale `Spec B`-scheme. -/
abbrev tensorEt (N : PtNbhd A Ω) : (Spec (.of B)).Etale := etOf (tensorMor B N) (etale_tensorMor B N)

/-- **`Spec (N.P.Ring ⊗[A] B) ⟶ W ×_Y X`**, an isomorphism of schemes. -/
def tensorIso (N : PtNbhd A Ω) : tensorEt B N ⟶ (etPull (specMor A B)).obj (stageEt N) :=
  MorphismProperty.Over.homMk (pullbackSpecIso A N.P.Ring B).inv rfl

instance isIso_tensorIso_left (N : PtNbhd A Ω) : IsIso (tensorIso B N).left :=
  inferInstanceAs (IsIso (pullbackSpecIso A N.P.Ring B).inv)

/-- Disjoint covers transport along isomorphisms. -/
lemma _root_.StableAdams.EtaleHomotopyType.Constructible.IsDisjointCover.comp_iso {X : Scheme.{u}}
    {ι : Type u} {T T' : X.Etale} {Z : ι → X.Etale}
    {π : ∀ i, Z i ⟶ T} (h : IsDisjointCover π) (g : T ⟶ T') [IsIso g.left] :
    IsDisjointCover (fun i => π i ≫ g) where
  mono i := by
    have := h.mono i
    exact (inferInstance : Mono ((π i).left ≫ g.left))
  cover t := by
    obtain ⟨i, y, hy⟩ := h.cover ((inv g.left) t)
    refine ⟨i, y, ?_⟩
    change g.left ((π i).left y) = t
    rw [hy, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  disj i j hij y y' hyy' := by
    apply h.disj i j hij y y'
    have k : ∀ x, (inv g.left) (g.left x) = x := fun x => by
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
      rfl
    have e := congrArg (inv g.left) hyy'
    change (inv g.left) (g.left ((π i).left y)) = (inv g.left) (g.left ((π j).left y')) at e
    rwa [k, k] at e

section Factors

variable [Module.Finite A B] [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))]

/-- The factor of a split stage at `M`, as an étale `Spec B`-scheme. -/
abbrev stageFacEt (S : SplitStage A Ω B) (M : MaximalSpectrum ((Sh A Ω) ⊗[A] B)) :
    (Spec (.of B)).Etale :=
  idemEt (R := .of (S.N.P.Ring ⊗[A] B)) (tensorMor B S.N) (etale_tensorMor B S.N) S.complete M

/-- **The factor maps of a split stage** into `W ×_Y X`. -/
def stageInc (S : SplitStage A Ω B) (M : MaximalSpectrum ((Sh A Ω) ⊗[A] B)) :
    stageFacEt B S M ⟶ (etPull (specMor A B)).obj (stageEt S.N) :=
  idemInc (R := .of (S.N.P.Ring ⊗[A] B)) (tensorMor B S.N) (etale_tensorMor B S.N) S.complete M ≫
    tensorIso B S.N

omit [IsSepClosed Ω] in
/-- **The factors of a split stage form a disjoint cover of `W ×_Y X`.** -/
theorem isDisjointCover_stage (S : SplitStage A Ω B) : IsDisjointCover (stageInc B S) :=
  (isDisjointCover_idem (R := .of (S.N.P.Ring ⊗[A] B)) (tensorMor B S.N) (etale_tensorMor B S.N)
    S.complete).comp_iso (tensorIso B S.N)

end Factors

/-- The geometric point of `Spec B` of an `A`-algebra map `ψ : B → Ω`, over `ȳ`. -/
def fibPtOf (ψ : B →ₐ[A] Ω) : FibPt (specMor A B) (specMor A Ω) :=
  ⟨Spec.map (ofHom ψ.toRingHom), specMap_comp_algebraMap ψ⟩

/-- The lifted point `(w, Spec ψ)` of `W ×_Y X` is `Spec (stagePt ψ)`. -/
lemma liftPt_stage_left (N : PtNbhd A Ω) (ψ : B →ₐ[A] Ω) :
    (liftPt (fibPtOf B ψ) (stagePtEt N)).left =
      Spec.map (ofHom (stagePt B N ψ).toRingHom) ≫ (pullbackSpecIso A N.P.Ring B).inv := by
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    have e1 : Spec.map (ofHom N.φ.toRingHom) = Spec.map (ofHom (stagePt B N ψ).toRingHom) ≫
        Spec.map (ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := N.P.Ring)
          (B := B))) := by
      rw [← Spec.map_comp]
      congr 1
      ext x
      change N.φ x = stagePt B N ψ (x ⊗ₜ 1)
      rw [stagePt, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    refine e1.trans ?_
    refine (congrArg (Spec.map (ofHom (stagePt B N ψ).toRingHom) ≫ ·)
      (pullbackSpecIso_inv_fst A N.P.Ring B).symm).trans ?_
    exact (Category.assoc _ _ _).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    have e1 : Spec.map (ofHom ψ.toRingHom) = Spec.map (ofHom (stagePt B N ψ).toRingHom) ≫
        Spec.map (ofHom (R := B) (S := N.P.Ring ⊗[A] B)
          (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)).toRingHom) := by
      rw [← Spec.map_comp]
      congr 1
      ext b
      change ψ b = stagePt B N ψ (1 ⊗ₜ b)
      rw [stagePt, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    refine e1.trans ?_
    refine (congrArg (Spec.map (ofHom (stagePt B N ψ).toRingHom) ≫ ·)
      (pullbackSpecIso_inv_snd A N.P.Ring B).symm).trans ?_
    exact (Category.assoc _ _ _).symm

variable [Module.Finite A B] [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))]

end StrictHenselization

end StableAdams.EtaleHomotopyType
