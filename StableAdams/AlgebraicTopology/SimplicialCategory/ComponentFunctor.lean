module

public import StableAdams.AlgebraicTopology.SimplicialCategory.MappingComplexEdge
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.TensorFrame
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The component category and simplicial components of mapping complexes

For the component quotients `π₀ C(a, b)`:

* `vert f : Map(a, b)_0`: the vertex of an ordinary arrow; `vert_bijective`;
* `isEdge_iff`: an edge `Δ[1] ⟶ Map(a, b)` from `f` to `g` is a `1`-simplex with faces
  `vert f`, `vert g`; `edgeRel_iff`: `edgeRel f g ↔ π₀Rel (vert f) (vert g)`;
* `toPi0_map_eq_iff`: two arrows have the same class in `π₀ C` iff their vertices lie in the same
  simplicial component (Mathlib `SSet.π₀`) of `Map(a, b)`;
* `pi0Functor`: an ordinary functor `φ` together with compatible maps `m : Map(a, b) ⟶
  Map(φa, φb)` (e.g. an enriched functor) induces `π₀ C ⥤ π₀ D`; if every `m` is a weak
  equivalence, it is fully faithful (`pi0Functor_full`, `pi0Functor_faithful`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  EnrichedCategory Opposite

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

open PuncturedCellRetraction.SimplicialModelData

lemma stdSimplex_map_eq_vtx (i : Fin 2) (k : ⦋0⦌ ⟶ ⦋1⦌) (hk : k.toOrderHom 0 = i) :
    SSet.stdSimplex.map k = ptIsoUnit.{v}.hom ≫ vtx i := by
  ext n x
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  simp only [vtx]
  simp
  rw [← hk]
  exact congrArg k.toOrderHom (Subsingleton.elim _ _)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The vertex of `Map(a, b)` of an ordinary arrow. -/
noncomputable def vert {a b : C} (f : a ⟶ b) : (sHom a b) _⦋0⦌ :=
  SSet.yonedaEquiv (ptIsoUnit.hom ≫ eHomEquiv SSet.{v} f)

lemma vert_bijective (a b : C) : Function.Bijective (vert (a := a) (b := b)) := by
  refine ⟨fun f g h => ?_, fun x => ?_⟩
  · have h' := SSet.yonedaEquiv.injective h
    exact (eHomEquiv SSet.{v}).injective ((cancel_epi _).1 h')
  · refine ⟨(eHomEquiv SSet.{v}).symm (ptIsoUnit.inv ≫ SSet.yonedaEquiv.symm x), ?_⟩
    rw [vert, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- The vertex as an equivalence. -/
noncomputable def vertEquiv (a b : C) : (a ⟶ b) ≃ (sHom a b) _⦋0⦌ :=
  Equiv.ofBijective _ (vert_bijective a b)

lemma δ_yonedaEquiv {a b : C} (e : Δ[1] ⟶ sHom a b) (i : Fin 2) :
    (sHom a b).δ i (SSet.yonedaEquiv e) =
      SSet.yonedaEquiv (ptIsoUnit.hom ≫ vtx (1 - i) ≫ e) := by
  change (sHom a b).map (SimplexCategory.δ i).op (SSet.yonedaEquiv e) = _
  rw [SSet.yonedaEquiv_naturality, stdSimplex_map_eq_vtx (1 - i), Category.assoc]
  fin_cases i <;> rfl

lemma isEdge_iff {a b : C} (e : Δ[1] ⟶ sHom a b) (f g : a ⟶ b) :
    IsEdge e f g ↔ (sHom a b).δ 1 (SSet.yonedaEquiv e) = vert f ∧
      (sHom a b).δ 0 (SSet.yonedaEquiv e) = vert g := by
  rw [δ_yonedaEquiv, δ_yonedaEquiv, vert, vert]
  have key : ∀ (x y : 𝟙_ SSet.{v} ⟶ sHom a b),
      SSet.yonedaEquiv (ptIsoUnit.hom ≫ x) = SSet.yonedaEquiv (ptIsoUnit.hom ≫ y) ↔ x = y :=
    fun x y => ⟨fun h => (cancel_epi _).1 (SSet.yonedaEquiv.injective h), fun h => by rw [h]⟩
  simp only [show (1 : Fin 2) - 1 = 0 from rfl, show (1 : Fin 2) - 0 = 1 from rfl, key]
  rfl

lemma edgeRel_iff {a b : C} (f g : a ⟶ b) :
    edgeRel f g ↔ SSet.π₀Rel (vert f) (vert g) := by
  constructor
  · rintro ⟨e, he⟩
    rw [isEdge_iff] at he
    exact ⟨SSet.Edge.mk (SSet.yonedaEquiv e) he.1 he.2⟩
  · rintro ⟨E⟩
    refine ⟨SSet.yonedaEquiv.symm E.edge, ?_⟩
    rw [isEdge_iff, Equiv.apply_symm_apply]
    exact ⟨E.src_eq, E.tgt_eq⟩

instance : HomRel.IsStableUnderPostcomp (edgeRel (C := C)) where
  comp_right g h := edgeRel_postcomp h g

instance : HomRel.IsStableUnderPrecomp (edgeRel (C := C)) where
  comp_left := fun f _ _ h => edgeRel_precomp h f

lemma eqvGen_iff_of_equiv {α β : Type*} (e : α ≃ β) (r : α → α → Prop) (s : β → β → Prop)
    (h : ∀ a b, r a b ↔ s (e a) (e b)) (a b : α) :
    Relation.EqvGen r a b ↔ Relation.EqvGen s (e a) (e b) := by
  constructor
  · intro hab
    induction hab with
    | rel x y hxy => exact .rel _ _ ((h x y).1 hxy)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · suffices H : ∀ x y, Relation.EqvGen s x y → Relation.EqvGen r (e.symm x) (e.symm y) by
      intro hab
      have := H _ _ hab
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact .rel _ _ ((h _ _).2 (by simpa using hxy))
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- **Two arrows have the same class in `π₀ C` iff their vertices lie in the same simplicial
component of the mapping complex.** -/
theorem toPi0_map_eq_iff {a b : C} (f g : a ⟶ b) :
    (toPi0 (C := C)).map f = toPi0.map g ↔
      SSet.π₀.mk (vert f) = SSet.π₀.mk (vert g) := by
  rw [SSet.π₀.mk_eq_mk_iff]
  change (Quotient.functor _).homRel f g ↔ _
  rw [Quotient.functor_homRel_eq_compClosure_eqvGen]
  exact eqvGen_iff_of_equiv (vertEquiv a b) _ _ (fun x y => by
    rw [HomRel.compClosure_iff_self, edgeRel_iff]; rfl) f g

/-! ### Induced functors on component categories -/

section Functor

variable {D : Type u'} [Category.{v} D] [SimplicialCategory D] (φ : C ⥤ D)
  (m : ∀ a b : C, sHom a b ⟶ sHom (φ.obj a) (φ.obj b))
  (hm : ∀ {a b : C} (f : a ⟶ b), eHomEquiv SSet.{v} f ≫ m a b = eHomEquiv SSet.{v} (φ.map f))

include hm in
lemma vert_map {a b : C} (f : a ⟶ b) : vert (φ.map f) = (m a b).app _ (vert f) := by
  rw [vert, ← hm, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

include hm in
lemma isEdge_map {a b : C} {e : Δ[1] ⟶ sHom a b} {f g : a ⟶ b} (he : IsEdge e f g) :
    IsEdge (e ≫ m a b) (φ.map f) (φ.map g) :=
  ⟨by rw [← Category.assoc, he.1, hm], by rw [← Category.assoc, he.2, hm]⟩

/-- **The functor on component categories** induced by `φ` and compatible maps of mapping
complexes. -/
noncomputable def pi0Functor : Pi0 C ⥤ Pi0 D :=
  CategoryTheory.Quotient.lift _ (φ ⋙ toPi0) fun _ _ _ _ ⟨_, he⟩ =>
    toPi0_map_eq_of_isEdge (isEdge_map φ m hm he)

lemma pi0Functor_map {a b : C} (f : a ⟶ b) :
    (pi0Functor φ m hm).map (toPi0.map f) = toPi0.map (φ.map f) := rfl

variable (hw : ∀ a b : C, SSetW.IsWeakEquivalence (m a b))

include hw in
/-- **Weak mapping complexes give a faithful functor on components.** -/
theorem pi0Functor_faithful : (pi0Functor φ m hm).Faithful where
  map_injective {X Y} := by
    obtain ⟨a⟩ := X
    obtain ⟨b⟩ := Y
    intro f g hfg
    obtain ⟨f, rfl⟩ := (Quotient.functor _).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor _).map_surjective g
    change toPi0.map (φ.map f) = toPi0.map (φ.map g) at hfg
    change toPi0.map f = toPi0.map g
    rw [toPi0_map_eq_iff, vert_map φ m hm, vert_map φ m hm] at hfg
    rw [toPi0_map_eq_iff]
    exact (hw a b).bijective_mapπ₀.1 hfg

include hw in
/-- **Weak mapping complexes give a full functor on components.** -/
theorem pi0Functor_full : (pi0Functor φ m hm).Full where
  map_surjective {X Y} := by
    obtain ⟨a⟩ := X
    obtain ⟨b⟩ := Y
    intro h
    obtain ⟨h, rfl⟩ := (Quotient.functor _).map_surjective h
    obtain ⟨x, hx⟩ := (hw a b).bijective_mapπ₀.2 (SSet.π₀.mk (vert h))
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨f, rfl⟩ := (vert_bijective a b).2 x
    refine ⟨toPi0.map f, ?_⟩
    change toPi0.map (φ.map f) = toPi0.map h
    rw [toPi0_map_eq_iff, vert_map φ m hm]
    exact hx

end Functor

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
