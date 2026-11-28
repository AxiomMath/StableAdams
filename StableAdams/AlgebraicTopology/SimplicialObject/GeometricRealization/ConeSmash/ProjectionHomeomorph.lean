module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.BlockProductHomeomorph
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.MappingConeSeparation
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.ForwardInjective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The canonical projection homeomorphism

* `smashHomeoAny g : Q(⋀ⱼ C(gⱼ)) ≃ₜ ⋀ⱼ M(gⱼ)` for an arbitrary finite index type (the empty
  smash is a point on both sides), with `smashHomeoAnyK` for `Q_k`;
* `prB b : K ×ₖ ∏ₖ D ⟶ D_b` and `prK : K ×ₖ ∏ₖ D ⟶ const K`, the projections;
* **`canonMap`**: `Q_k(K ×ₖ ∏ₖ_b D_b) → K ×ₖ ∏ₖ_b Q_k(D_b)`, `z ↦ (Q(prK) z, (Q_k(pr_b) z)_b)`;
* **`coe_canonHomeo`**: `canonMap` is the homeomorphism `canonHomeo`;
* `t2Space_MSmash_any`: `⋀ⱼ M(gⱼ)` is Hausdorff for Hausdorff `U`, `A`.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-! ### The flat comparison for any finite index -/

section Flat

variable {ι : Type} {U A : ι → Type u} [∀ j, TopologicalSpace (U j)]
  [∀ j, TopologicalSpace (A j)] (g : ∀ j, C(U j, A j))

theorem subsingleton_DPt_of_isEmpty [IsEmpty ι] (s : SimplexCategory) :
    Subsingleton (DPt (U := U) (A := A) s) :=
  ⟨fun d d' => by
    obtain ⟨x, rfl⟩ := smashOf_surjective d
    obtain ⟨x', rfl⟩ := smashOf_surjective d'
    rw [Subsingleton.elim x x']⟩

theorem subsingleton_MSmash_of_isEmpty [IsEmpty ι] : Subsingleton (MSmash g) :=
  ⟨fun d d' => by
    obtain ⟨x, rfl⟩ := smashOf_surjective d
    obtain ⟨x', rfl⟩ := smashOf_surjective d'
    rw [Subsingleton.elim x x']⟩

theorem subsingleton_Q_of_isEmpty [IsEmpty ι] : Subsingleton (Q (coneSmash g)) := by
  have key : ∀ (s : SimplexCategory) (d : DPt (U := U) (A := A) s) (t : Δ.{u} s),
      mk (Z := coneSmash g) s d t = mk (Z := coneSmash g) (SimplexCategory.mk 0)
        (smashOf isEmptyElim) pt0 := by
    intro s d t
    have := mk_rel (Z := coneSmash g) (SimplexCategory.const s (SimplexCategory.mk 0) 0)
      (smashOf isEmptyElim) t
    rw [show simplexMap (SimplexCategory.const s (SimplexCategory.mk 0) 0) t = pt0 from
      Subsingleton.elim _ _] at this
    rw [← this]
    exact congrArg (fun d => mk (Z := coneSmash g) s d t)
      ((subsingleton_DPt_of_isEmpty (U := U) (A := A) s).elim _ _)
  refine ⟨fun p p' => ?_⟩
  obtain ⟨s, d, t, rfl⟩ := mk_surjective p
  obtain ⟨s', d', t', rfl⟩ := mk_surjective p'
  rw [key s d t, key s' d' t']

theorem smashFwd_bijective [Fintype ι] : Function.Bijective (smashFwd g) := by
  rcases isEmpty_or_nonempty ι with h | h
  · haveI := subsingleton_Q_of_isEmpty g
    haveI := subsingleton_MSmash_of_isEmpty g
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y =>
      ⟨mk (Z := coneSmash g) (SimplexCategory.mk 0) (smashOf isEmptyElim) pt0, Subsingleton.elim _ _⟩⟩
  · exact ⟨smashFwd_injective g, smashFwd_surjective g (finEquiv ι)⟩

variable [Fintype ι] [∀ j, IsGeneratedBy tests.{u} (U j)] [∀ j, IsGeneratedBy tests.{u} (A j)]

/-- **The flat comparison for any finite index** `Q(⋀ⱼ C(gⱼ)) ≃ₜ ⋀ⱼ M(gⱼ)`. -/
def smashHomeoAny : Q (coneSmash g) ≃ₜ MSmash g where
  toEquiv := Equiv.ofBijective _ (smashFwd_bijective g)
  continuous_toFun := (smashFwd g).continuous
  continuous_invFun := by
    change Continuous ((Equiv.ofBijective _ (smashFwd_bijective g)).symm : MSmash g → Q (coneSmash g))
    rcases isEmpty_or_nonempty ι with h | h
    · haveI := subsingleton_MSmash_of_isEmpty g
      set e := (Equiv.ofBijective _ (smashFwd_bijective g)).symm
      have : (e : MSmash g → Q (coneSmash g)) = fun _ => e (smashBase _ _) :=
        funext fun y => congrArg e (Subsingleton.elim _ _)
      rw [this]
      exact continuous_const
    · have : ((Equiv.ofBijective _ (smashFwd_bijective g)).symm : MSmash g → Q (coneSmash g)) =
          (smashHomeo g).symm := by
        funext y
        apply smashFwd_injective g
        exact (Equiv.ofBijective_apply_symm_apply (smashFwd g) (smashFwd_bijective g) y).trans
          ((smashHomeo g).apply_symm_apply y).symm
      rw [this]
      exact (smashHomeo g).symm.continuous

/-- The flat comparison for `Q_k`, any finite index. -/
def smashHomeoAnyK : Qk (coneSmash g) ≃ₜ MSmash g :=
  (kifyHomeomorph (smashHomeoAny g)).trans (IsGeneratedBy.homeomorph (X := tests.{u}) (Y := MSmash g))

theorem smashHomeoAnyK_apply (s : SimplexCategory) (d : DPt (U := U) (A := A) s) (t : Δ.{u} s) :
    smashHomeoAnyK g (WithGeneratedByTopology.equiv.symm (mk (Z := coneSmash g) s d t)) =
      fwdS g s (d, t) := rfl

end Flat

/-! ### Projections and the canonical map -/

variable {β : Type} {κ : β → Type} {U A : ∀ b, κ b → Type u} [∀ b j, TopologicalSpace (U b j)]
  [∀ b j, TopologicalSpace (A b j)] (f : ∀ b j, C(U b j, A b j)) (K : Type u) [TopologicalSpace K]

/-- The projection onto block `b`. -/
def prB (b : β) : blockProd f K ⟶ coneSmash (f b) where
  app s := TopCat.ofHom ⟨fun w => (WithGeneratedByTopology.equiv w).2 b,
    (continuous_apply b).comp (continuous_snd.comp WithGeneratedByTopology.continuous_equiv)⟩
  naturality _ _ _ := rfl

/-- The projection onto the constant factor. -/
def prK : blockProd f K ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of K) where
  app s := TopCat.ofHom ⟨fun w => (WithGeneratedByTopology.equiv w).1,
    continuous_fst.comp WithGeneratedByTopology.continuous_equiv⟩
  naturality _ _ _ := rfl

/-- **The canonical map** `Q_k(K ×ₖ ∏ₖ_b D_b) → K ×ₖ ∏ₖ_b Q_k(D_b)` induced by the projections. -/
def canonMap : C(Qk (blockProd f K), kify.{u} (K × ∀ b, Qk (coneSmash (f b)))) where
  toFun z := WithGeneratedByTopology.equiv.symm
    (constHomeo (TopCat.of K) (map (prK f K) (WithGeneratedByTopology.equiv z)),
      fun b => kmap (prB f K b) z)
  continuous_toFun := continuous_symm_comp
    (((constHomeo (TopCat.of K)).continuous.comp ((map (prK f K)).continuous.comp
      WithGeneratedByTopology.continuous_equiv)).prodMk (continuous_pi fun b => (kmap _).continuous))

variable [Fintype β] [∀ b, Fintype (κ b)] [∀ b j, IsGeneratedBy tests.{u} (U b j)]
  [∀ b j, IsGeneratedBy tests.{u} (A b j)]

/-- **The canonical projection homeomorphism.** -/
def canonHomeo : Qk (blockProd f K) ≃ₜ kify.{u} (K × ∀ b, Qk (coneSmash (f b))) :=
  (blockHomeoK f K).trans (kifyHomeomorph ((Homeomorph.refl K).prodCongr
    (Homeomorph.piCongrRight fun b => (smashHomeoAnyK (f b)).symm)))

/-- **The canonical homeomorphism is the map induced by the projections.** -/
theorem coe_canonHomeo : ⇑(canonHomeo f K) = canonMap f K := by
  funext z
  obtain ⟨s, w, t, hz⟩ := mk_surjective (WithGeneratedByTopology.equiv z)
  obtain ⟨k, x, rfl⟩ := exists_bOf K w
  have hz' : z = WithGeneratedByTopology.equiv.symm (mk (Z := blockProd f K) s (bOf K k x) t) := by
    rw [hz]; exact (Equiv.symm_apply_apply _ _).symm
  rw [hz']
  apply (WithGeneratedByTopology.equiv (X := tests.{u})).injective
  refine Prod.ext rfl (funext fun b => ?_)
  change (smashHomeoAnyK (f b)).symm (smashOf fun j => fwdFun (f b j) s (x ⟨b, j⟩, t)) = _
  rw [Homeomorph.symm_apply_eq]
  rfl

/-! ### Separation -/

omit [∀ b j, IsGeneratedBy tests.{u} (U b j)] [∀ b j, IsGeneratedBy tests.{u} (A b j)] in
theorem t2Space_MSmash_any {ι : Type} [Fintype ι] {U' A' : ι → Type u} [∀ j, TopologicalSpace (U' j)]
    [∀ j, TopologicalSpace (A' j)] [∀ j, T2Space (U' j)] [∀ j, T2Space (A' j)]
    (g : ∀ j, C(U' j, A' j)) : T2Space (MSmash g) := by
  rcases isEmpty_or_nonempty ι with h | h
  · haveI := subsingleton_MSmash_of_isEmpty g
    exact ⟨fun x y hxy => absurd (Subsingleton.elim x y) hxy⟩
  · exact t2Space_mSmash g

end StableAdams.SimplicialSpaceRealization
