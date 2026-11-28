/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.RingTheory.Henselian.StrictHenselization.TensorGeometricPoint
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.StrictHenselization.ResidueField
import StableAdams.RingTheory.Henselian.StrictHenselization.UniversalProperty
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale neighbourhoods on the factors of a split stage

Let `A → Ω` be a geometric point, `B` a finite `A`-algebra, and `Sh A Ω` the strict
henselization.

* `SplitStage B`: a pointed étale neighbourhood `N` of `A → Ω` together with complete orthogonal
  idempotents of `N.P.Ring ⊗[A] B` lifting the splitting idempotents of `Sh A Ω ⊗[A] B`. Such stages exist (`SplitStage.nonempty`). They form a category, and
  every map of neighbourhoods out of a stage carries a stage structure (`SplitStage.map`).

Now fix a geometric point of `Spec B` over `A → Ω`, given as an `A`-compatible `B`-algebra
structure on an algebraically closed `Ω`. Let `M` be its maximal ideal of `Sh A Ω ⊗[A] B`
(`geomPtMax`).

* `fac S`: the factor `(N.P.Ring ⊗[A] B) ⧸ (1 - e_M)` of a stage, a `B`-algebra with the point
  `facPt S`; `facSh`: the factor of `Sh A Ω ⊗[A] B`, a strictly henselian local ring whose maximal
  ideal is the kernel of its point (`facShPt_eq_zero_iff`).
* `facSh` is the filtered colimit of the `fac S`, elementwise (`exists_facToSh_eq`,
  `exists_facMap_eq_zero`, `exists_facMap_eq`).
* **`exists_facLift`**: every pointed standard étale neighbourhood `Q` of the point of `Spec B`
  maps over `B`, compatibly with the points, to the factor of a later stage. The proof takes the
  Hensel lift into `facSh` (`exists_stage_lift`) and descends the root and the inverse
  of `g` to a stage.

These are the ring-level neighbourhood conditions for the factor at one geometric point in the
stalk formula `(f_* F)_ȳ ≅ ∏_{x̄} F_x̄` for finite `f` (SGA 4 VIII 5.5).
-/

noncomputable section

universe u

open CategoryTheory TensorProduct IsLocalRing Polynomial

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]

section Stage

variable (B : Type u) [CommRing B] [Algebra A B]

omit [Algebra A Ω] in
lemma mem_span_one_sub_iff {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e) (x : R) :
    x ∈ Ideal.span {1 - e} ↔ e * x = 0 := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    have : e * (c * (1 - e)) = c * (e - e * e) := by ring
    rw [this, he.eq, sub_self, mul_zero]
  · intro h
    refine ⟨x, ?_⟩
    have : x * (1 - e) = x - e * x := by ring
    rw [this, h, sub_zero]

lemma stT_id (N : PtNbhd A Ω) (x : N.P.Ring ⊗[A] B) : stT B (𝟙 N) x = x := by
  change ((AlgHom.id A N.P.Ring).toLinearMap.rTensor B) x = x
  simp

lemma stT_comp {N L L' : PtNbhd A Ω} (f : N ⟶ L) (g : L ⟶ L') (x : N.P.Ring ⊗[A] B) :
    stT B (f ≫ g) x = stT B g (stT B f x) := sT_comp B f g x

lemma toShT_stT {N L : PtNbhd A Ω} (f : N ⟶ L) (x : N.P.Ring ⊗[A] B) :
    toShT B L (stT B f x) = toShT B N x := rT_sT B f x

variable [Module.Finite A B] [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))]

variable (A Ω) in
/-- **A split stage**: a pointed étale neighbourhood with complete orthogonal idempotents lifting
the splitting idempotents of `Sh A Ω ⊗[A] B`. -/
structure SplitStage where
  /-- The neighbourhood. -/
  N : PtNbhd A Ω
  /-- The idempotents. -/
  e : MaximalSpectrum ((Sh A Ω) ⊗[A] B) → N.P.Ring ⊗[A] B
  complete : CompleteOrthogonalIdempotents e
  toShT_e : ∀ M, toShT B N (e M) = Constructible.splitIdem (Sh A Ω) M

variable {B}

/-- Maps of split stages: maps of neighbourhoods carrying the idempotents. -/
def SplitStage.Hom (S T : SplitStage A Ω B) : Type u :=
  {g : S.N ⟶ T.N // ∀ M, stT B g (S.e M) = T.e M}

instance instCategorySplitStage : Category (SplitStage A Ω B) where
  Hom := SplitStage.Hom
  id S := ⟨𝟙 S.N, fun M => stT_id B S.N _⟩
  comp f g := ⟨f.1 ≫ g.1, fun M => by rw [stT_comp, f.2, g.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

lemma SplitStage.comp_val {S T U : SplitStage A Ω B} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- The stage structure carried along a map of neighbourhoods. -/
abbrev SplitStage.map (S : SplitStage A Ω B) {N : PtNbhd A Ω} (g : S.N ⟶ N) :
    SplitStage A Ω B where
  N := N
  e M := stT B g (S.e M)
  complete := by exact S.complete.map (stT B g).toRingHom
  toShT_e M := by rw [toShT_stT, S.toShT_e]

/-- The map to the carried stage. -/
def SplitStage.toMap (S : SplitStage A Ω B) {N : PtNbhd A Ω} (g : S.N ⟶ N) :
    S ⟶ S.map g := ⟨g, fun _ => rfl⟩

variable (B) in
/-- **Split stages exist** for `B` finite over `A`. -/
theorem SplitStage.nonempty : Nonempty (SplitStage A Ω B) := by
  obtain ⟨N, e, hc, he⟩ := exists_stage_splitIdem (A := A) (Ω := Ω) B
  exact ⟨⟨N, e, hc, he⟩⟩

end Stage

section Factor

variable (B : Type u) [CommRing B] [Algebra A B] [Algebra B Ω] [IsScalarTower A B Ω]
  [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] [Module.Finite A B] [IsAlgClosed Ω]

variable (A Ω) in
/-- The geometric point of `Spec B` given by the `B`-algebra `Ω`. -/
abbrev ψB : B →ₐ[A] Ω := IsScalarTower.toAlgHom A B Ω

variable (A Ω) in
/-- Its maximal ideal of `Sh A Ω ⊗[A] B`. -/
abbrev pM : MaximalSpectrum ((Sh A Ω) ⊗[A] B) := geomPtMax B (ψB A Ω B)

variable (A Ω) in
/-- The factor of `Sh A Ω ⊗[A] B` at the point. -/
abbrev facSh : Type u :=
  ((Sh A Ω) ⊗[A] B) ⧸ Ideal.span {1 - Constructible.splitIdem (Sh A Ω) (pM A Ω B)}

variable (A Ω) in
/-- The quotient map onto `facSh`. -/
abbrev facShMk : (Sh A Ω) ⊗[A] B →+* facSh A Ω B := Ideal.Quotient.mk _

instance algebraFacSh : Algebra B (facSh A Ω B) :=
  ((facShMk A Ω B).comp (Algebra.TensorProduct.includeRight (R := A) (A := Sh A Ω)).toRingHom).toAlgebra

instance isStrictlyHenselian_facSh : IsStrictlyHenselian (facSh A Ω B) :=
  Constructible.isStrictlyHenselian_factor (R := Sh A Ω) _

instance isSepClosed_residueField_facSh : IsSepClosed (ResidueField (facSh A Ω B)) :=
  IsStrictlyHenselian.isSepClosed

omit [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] in
variable (A Ω) in
lemma splitIdem_pM_idem :
    IsIdempotentElem (Constructible.splitIdem (Sh A Ω) (pM A Ω B)) :=
  Constructible.splitIdem_idem _

variable (A Ω) in
/-- The point of `facSh`. -/
def facShPt : facSh A Ω B →ₐ[B] Ω :=
  { Ideal.Quotient.lift _ (extPt B (ψB A Ω B)).toRingHom (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have h1 := extPt_splitIdem B (ψB A Ω B) (pM A Ω B)
      simp only [↓reduceIte] at h1
      change extPt B _ (c * (1 - _)) = 0
      rw [map_mul, map_sub, map_one, h1, sub_self, mul_zero]) with
    commutes' := fun b => by
      change extPt B (ψB A Ω B) ((1 : Sh A Ω) ⊗ₜ b) = algebraMap B Ω b
      rw [extPt_tmul, map_one, one_mul]
      rfl }

lemma facShPt_mk (x : (Sh A Ω) ⊗[A] B) :
    facShPt A Ω B (facShMk A Ω B x) = extPt B (ψB A Ω B) x := rfl

variable (A Ω) in
/-- **The point of `facSh` kills exactly its maximal ideal.** -/
theorem facShPt_eq_zero_iff (b : facSh A Ω B) :
    facShPt A Ω B b = 0 ↔ b ∈ maximalIdeal (facSh A Ω B) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hmax : ((maximalIdeal (facSh A Ω B)).comap (facShMk A Ω B)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmem : 1 - Constructible.splitIdem (Sh A Ω) (pM A Ω B) ∈
      (maximalIdeal (facSh A Ω B)).comap (facShMk A Ω B) := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact Ideal.zero_mem _
  have hc : (maximalIdeal (facSh A Ω B)).comap (facShMk A Ω B) =
      (pM A Ω B).asIdeal :=
    congrArg MaximalSpectrum.asIdeal
      (Constructible.eq_of_one_sub_splitIdem_mem (R := Sh A Ω) (N := ⟨_, hmax⟩) hmem)
  change facShPt A Ω B (facShMk A Ω B x) = 0 ↔ x ∈ (maximalIdeal _).comap (facShMk A Ω B)
  rw [hc, geomPtMax_asIdeal, RingHom.mem_ker, facShPt_mk]

variable {B}

/-- The factor of a split stage at the point. -/
abbrev fac (S : SplitStage A Ω B) : Type u :=
  (S.N.P.Ring ⊗[A] B) ⧸ Ideal.span {1 - S.e (pM A Ω B)}

/-- The quotient map onto `fac S`. -/
abbrev facMk (S : SplitStage A Ω B) : S.N.P.Ring ⊗[A] B →+* fac S := Ideal.Quotient.mk _

instance algebraFac (S : SplitStage A Ω B) : Algebra B (fac S) :=
  ((facMk S).comp (Algebra.TensorProduct.includeRight (R := A) (A := S.N.P.Ring)).toRingHom).toAlgebra

lemma algebraMap_fac (S : SplitStage A Ω B) (b : B) :
    algebraMap B (fac S) b = facMk S ((1 : S.N.P.Ring) ⊗ₜ b) := rfl

omit [Algebra B Ω] [IsScalarTower A B Ω] [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))]
    [Module.Finite A B] [IsAlgClosed Ω] in
lemma toShT_tmul_one (N : PtNbhd A Ω) (b : B) :
    toShT B N ((1 : N.P.Ring) ⊗ₜ b) = (1 : Sh A Ω) ⊗ₜ b := by
  rw [toShT, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

omit [Algebra B Ω] [IsScalarTower A B Ω] [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))]
    [Module.Finite A B] [IsAlgClosed Ω] in
lemma stT_tmul_one {N L : PtNbhd A Ω} (f : N ⟶ L) (b : B) :
    stT B f ((1 : N.P.Ring) ⊗ₜ b) = (1 : L.P.Ring) ⊗ₜ b := by
  rw [stT, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

/-- `fac S ⟶ facSh`. -/
def facToSh (S : SplitStage A Ω B) : fac S →ₐ[B] facSh A Ω B :=
  { Ideal.quotientMap _ (toShT B S.N).toRingHom (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      change toShT B S.N (1 - S.e (pM A Ω B)) ∈ _
      rw [map_sub, map_one, S.toShT_e]
      exact Ideal.mem_span_singleton_self _) with
    commutes' := fun b => by
      change facShMk A Ω B (toShT B S.N ((1 : S.N.P.Ring) ⊗ₜ b)) = _
      rw [toShT_tmul_one]
      rfl }

lemma facToSh_mk (S : SplitStage A Ω B) (x : S.N.P.Ring ⊗[A] B) :
    facToSh S (facMk S x) = facShMk A Ω B (toShT B S.N x) := rfl

/-- `fac S ⟶ fac T` along a map of stages. -/
def facMap {S T : SplitStage A Ω B} (t : S ⟶ T) : fac S →ₐ[B] fac T :=
  { Ideal.quotientMap _ (stT B t.1).toRingHom (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      change stT B t.1 (1 - S.e (pM A Ω B)) ∈ _
      rw [map_sub, map_one, t.2]
      exact Ideal.mem_span_singleton_self _) with
    commutes' := fun b => by
      change facMk T (stT B t.1 ((1 : S.N.P.Ring) ⊗ₜ b)) = _
      rw [stT_tmul_one]
      rfl }

lemma facMap_mk {S T : SplitStage A Ω B} (t : S ⟶ T) (x : S.N.P.Ring ⊗[A] B) :
    facMap t (facMk S x) = facMk T (stT B t.1 x) := rfl

lemma facToSh_facMap {S T : SplitStage A Ω B} (t : S ⟶ T) (x : fac S) :
    facToSh T (facMap t x) = facToSh S x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change facShMk A Ω B (toShT B T.N (stT B t.1 y)) = facShMk A Ω B (toShT B S.N y)
  rw [toShT_stT]

/-- The point of a stage factor. -/
def facPt (S : SplitStage A Ω B) : fac S →ₐ[B] Ω := (facShPt A Ω B).comp (facToSh S)

lemma facPt_facMap {S T : SplitStage A Ω B} (t : S ⟶ T) (x : fac S) :
    facPt T (facMap t x) = facPt S x := by
  simp only [facPt, AlgHom.comp_apply, facToSh_facMap]

/-- **Elements of `facSh` come from stage factors.** -/
theorem exists_facToSh_eq (S : SplitStage A Ω B) (z : facSh A Ω B) :
    ∃ (T : SplitStage A Ω B) (_ : S ⟶ T) (x : fac T), facToSh T x = z := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨N₁, y, hy⟩ := exists_stage_tensor B w
  obtain ⟨L, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs S.N N₁
  refine ⟨S.map f, S.toMap f, facMk (S.map f) (stT B g y), ?_⟩
  rw [facToSh_mk]
  change facShMk A Ω B (toShT B L (stT B g y)) = facShMk A Ω B w
  rw [toShT_stT, toShT_apply, hy]

/-- **Vanishing in `facSh` descends to a later stage factor.** -/
theorem exists_facMap_eq_zero (S : SplitStage A Ω B) (x : fac S)
    (hx : facToSh S x = 0) : ∃ (T : SplitStage A Ω B) (t : S ⟶ T), facMap t x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : toShT B S.N (S.e (pM A Ω B) * y) = 0 := by
    have h1 : toShT B S.N y ∈ Ideal.span
        {1 - Constructible.splitIdem (Sh A Ω) (pM A Ω B)} :=
      Ideal.Quotient.eq_zero_iff_mem.1 hx
    rw [mem_span_one_sub_iff (splitIdem_pM_idem A Ω B)] at h1
    rw [map_mul, S.toShT_e]
    exact h1
  obtain ⟨L, g, hg⟩ := exists_zero_tensor B _ h0
  refine ⟨S.map g, S.toMap g, ?_⟩
  change facMk (S.map g) (stT B g y) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.2
  rw [mem_span_one_sub_iff ((S.map g).complete.idem (pM A Ω B))]
  change stT B g (S.e (pM A Ω B)) * stT B g y = 0
  rw [← map_mul]
  exact hg

/-- Equalities in `facSh` descend to a later stage factor. -/
theorem exists_facMap_eq (S : SplitStage A Ω B) (x x' : fac S)
    (hx : facToSh S x = facToSh S x') :
    ∃ (T : SplitStage A Ω B) (t : S ⟶ T), facMap t x = facMap t x' := by
  obtain ⟨T, t, ht⟩ := exists_facMap_eq_zero S (x - x') (by rw [map_sub, hx, sub_self])
  exact ⟨T, t, sub_eq_zero.1 (by rw [← map_sub]; exact ht)⟩

/-- **Lifting pointed étale neighbourhoods of the point of `Spec B` to a stage factor.** -/
theorem exists_facLift (S : SplitStage A Ω B) (Q : PtNbhd B Ω) :
    ∃ (T : SplitStage A Ω B) (_ : S ⟶ T) (h : Q.P.Ring →ₐ[B] fac T),
      ∀ y, facPt T (h y) = Q.φ y := by
  have hβ := facShPt_eq_zero_iff A Ω B
  obtain ⟨h₀, hh₀⟩ := exists_stage_lift (facShPt A Ω B) hβ Q
    (separableClosure_le_range hβ (φ_mem_separableClosure Q Q.P.X))
  have hX : Q.P.HasMap (h₀ Q.P.X) := StandardEtalePair.hasMap_X.map h₀
  obtain ⟨v, hv⟩ := hX.2.exists_right_inv
  -- the root and the inverse at stages
  obtain ⟨T₁, t₁, r₁, hr₁⟩ := exists_facToSh_eq S (h₀ Q.P.X)
  obtain ⟨T₂, t₂, v₂, hv₂⟩ := exists_facToSh_eq T₁ v
  let r₂ := facMap t₂ r₁
  have hr₂ : facToSh T₂ r₂ = h₀ Q.P.X := by rw [facToSh_facMap, hr₁]
  -- kill `f(r)`
  obtain ⟨T₃, t₃, ht₃⟩ := exists_facMap_eq_zero T₂ (aeval r₂ Q.P.f) (by
    rw [← aeval_algHom_apply, hr₂]; exact hX.1)
  let r₃ := facMap t₃ r₂
  -- kill `g(r) v - 1`
  obtain ⟨T₄, t₄, ht₄⟩ := exists_facMap_eq_zero T₃
    (aeval r₃ Q.P.g * facMap t₃ v₂ - 1) (by
      rw [map_sub, map_mul, map_one, ← aeval_algHom_apply, facToSh_facMap, facToSh_facMap,
        hr₁, facToSh_facMap, hv₂, hv, sub_self])
  let r₄ := facMap t₄ r₃
  have hmap : Q.P.HasMap r₄ := by
    refine ⟨?_, ?_⟩
    · change aeval (facMap t₄ (facMap t₃ r₂)) Q.P.f = 0
      rw [aeval_algHom_apply, aeval_algHom_apply, ht₃, map_zero]
    · refine IsUnit.of_mul_eq_one (facMap t₄ (facMap t₃ v₂)) ?_
      have := ht₄
      rw [map_sub, map_mul, map_one, sub_eq_zero, ← aeval_algHom_apply] at this
      exact this
  refine ⟨T₄, t₁ ≫ t₂ ≫ t₃ ≫ t₄, Q.P.lift r₄ hmap, fun y => ?_⟩
  have e : (facPt T₄).comp (Q.P.lift r₄ hmap) = Q.φ := by
    apply StandardEtalePair.hom_ext
    rw [AlgHom.comp_apply, StandardEtalePair.lift_X]
    change facPt T₄ (facMap t₄ (facMap t₃ (facMap t₂ r₁))) = Q.φ Q.P.X
    rw [facPt_facMap, facPt_facMap, facPt_facMap, facPt, AlgHom.comp_apply, hr₁, hh₀]
  exact congrArg (fun χ => χ y) e

end Factor

end StrictHenselization

end StableAdams.EtaleHomotopyType
