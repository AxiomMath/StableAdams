module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.Basic
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOpenGluing
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.LocalOnTarget

@[expose] public section

/-!
# The realization of an augmented simplicial space, restricted over an open subset

Let `Y : Δᵒᵖ ⥤ TopCat` be a simplicial space with augmentation `ε : Y ⟶ const T`. Write `Q` for
the coend realization (`StableAdams.SimplicialSpaceRealization.Coend`).

* `augQ ε : C(Q Y, T)`, `[y, t] ↦ ε(y)`;
* `restr ε U`: the levelwise restriction `n ↦ ε_n⁻¹(U)` over a subset `U ⊆ T`, with augmentation
  `restrAug ε U : restr ε U ⟶ const U`;
* `genAug_rel`, `genAug_eqvGen`: the relation of `Q Y` preserves `ε`, so every relation chain
  between generators over `U` stays over `U` (`eqvGen_restr`);
* **`isWeak_restrictPre_augQ_iff`** (for open `U`): `augQ ε` restricted over `U` is a weak
  equivalence iff `augQ` of the restricted augmented space is one. The two maps are conjugate by
  the homeomorphism `Q (restr ε U) ≃ₜ augQ ε ⁻¹' U` (`restrHomeo`).

Combined with `LocalWeak.isWeak_of_openCover`, this reduces "`Q Y → T` is a weak equivalence" to
the same statement over the members of any open cover of `T` closed under intersections
(`isWeak_augQ_of_openCover`).
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set Topology

namespace StableAdams.EtaleHomotopyType

namespace AugRealization

open StableAdams.SimplicialSpaceRealization

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T : TopCat.{u}}
  (ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

lemma ε_map {m n : SimplexCategory} (α : m ⟶ n) (z : Y.obj (op n)) :
    ε.app (op m) (Y.map α.op z) = ε.app (op n) z := by
  have := congrArg (fun g => g z) (congrArg TopCat.Hom.hom (ε.naturality α.op))
  simpa using this

/-- **The realized augmentation** `Q Y → T`. -/
def augQ : C(Q Y, T) :=
  lift (fun n => (ε.app (op n)).hom.comp ContinuousMap.fst) (fun α z _ => ε_map ε α z)

@[simp] lemma augQ_mk (n : SimplexCategory) (z : Y.obj (op n)) (t : Δ.{u} n) :
    augQ ε (mk n z t) = ε.app (op n) z := rfl

/-- The levelwise restriction over `U ⊆ T`. -/
def restr (U : Set T) : SimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj n := TopCat.of ((ε.app n) ⁻¹' U)
  map {n n'} α := TopCat.ofHom ⟨fun z => ⟨Y.map α z.1, by
      have := congrArg (fun g => g z.1) (congrArg TopCat.Hom.hom (ε.naturality α))
      change ε.app n' (Y.map α z.1) ∈ U
      have h2 : ε.app n' (Y.map α z.1) = ε.app n z.1 := by simpa using this
      rw [h2]; exact z.2⟩, by fun_prop⟩
  map_id n := by
    ext z
    change Y.map (𝟙 n) z.1 = z.1
    simp
  map_comp f g := by
    ext z
    change Y.map (f ≫ g) z.1 = Y.map g (Y.map f z.1)
    simp

/-- The restricted augmentation. -/
def restrAug (U : Set T) :
    restr ε U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of U) where
  app n := TopCat.ofHom ⟨fun z => ⟨ε.app n z.1, z.2⟩, by fun_prop⟩
  naturality {n n'} α := by
    ext z
    apply Subtype.ext
    change ε.app n' (Y.map α z.1) = ε.app n z.1
    have := congrArg (fun g => g z.1) (congrArg TopCat.Hom.hom (ε.naturality α))
    exact this

/-- The inclusion of the restriction. -/
def restrIncl (U : Set T) : restr ε U ⟶ Y where
  app n := TopCat.ofHom ⟨fun z => z.1, by fun_prop⟩
  naturality _ _ _ := rfl

/-- The augmentation value of a generator. -/
def genAug (a : Gen Y) : T := ε.app (op a.1) a.2.1

lemma genAug_rel {a b : Gen Y} (h : Rel Y a b) : genAug ε a = genAug ε b := by
  cases h with
  | mk α z t => exact ε_map ε α z

lemma genAug_eqvGen {a b : Gen Y} (h : Relation.EqvGen (Rel Y) a b) : genAug ε a = genAug ε b := by
  induction h with
  | rel _ _ h => exact genAug_rel ε h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A generator over `U`, as a generator of the restriction. -/
def genLift (U : Set T) (a : Gen Y) (ha : genAug ε a ∈ U) : Gen (restr ε U) :=
  ⟨a.1, (⟨a.2.1, ha⟩, a.2.2)⟩

/-- **Relation chains over `U` stay over `U`.** -/
lemma eqvGen_restr (U : Set T) {a b : Gen Y} (h : Relation.EqvGen (Rel Y) a b)
    (ha : genAug ε a ∈ U) (hb : genAug ε b ∈ U) :
    Relation.EqvGen (Rel (restr ε U)) (genLift ε U a ha) (genLift ε U b hb) := by
  induction h with
  | rel a b h =>
    cases h with
    | mk α z t =>
      exact Relation.EqvGen.rel _ _ (Rel.mk (Z := restr ε U) α ⟨z, hb⟩ t)
  | refl => exact Relation.EqvGen.refl _
  | symm a b hab ih => exact Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b c hab hbc ih ih' =>
    have hb' : genAug ε b ∈ U := (genAug_eqvGen ε hab) ▸ ha
    exact Relation.EqvGen.trans _ _ _ (ih ha hb') (ih' hb' hb)

/-- The map `Q (restr ε U) ⟶ Q Y`. -/
abbrev restrQ (U : Set T) : C(Q (restr ε U), Q Y) := map (restrIncl ε U)

lemma augQ_restrQ (U : Set T) (x : Q (restr ε U)) : augQ ε (restrQ ε U x) ∈ U := by
  obtain ⟨n, z, t, rfl⟩ := mk_surjective x
  exact z.2

/-- **`Q (restr ε U) ⟶ Q Y` is injective.** -/
lemma restrQ_injective (U : Set T) : Function.Injective (restrQ ε U) := by
  intro x y hxy
  obtain ⟨n, z, t, rfl⟩ := mk_surjective x
  obtain ⟨n', z', t', rfl⟩ := mk_surjective y
  have h := Quot.eqvGen_exact (r := Rel Y) hxy
  exact Quot.eqvGen_sound (eqvGen_restr ε U h z.2 z'.2)

variable {ε}

/-- **`Q (restr ε U) ⟶ Q Y` is an open embedding** for open `U`. -/
lemma isOpenEmbedding_restrQ {U : Set T} (hU : IsOpen U) : IsOpenEmbedding (restrQ ε U) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (restrQ ε U).continuous
    (restrQ_injective ε U) fun O hO => ?_
  refine (isQuotientMap_quotMk (Z := Y)).isOpen_preimage.1 ?_
  rw [isOpen_sigma_iff]
  intro n
  -- the `n`-th piece of the preimage of the image
  have hset : ((Sigma.mk (β := fun n : SimplexCategory => Y.obj (op n) × Δ.{u} n) n) ⁻¹' (Quot.mk (Rel Y) ⁻¹' (restrQ ε U '' O)) :
      Set (Y.obj (op n) × Δ.{u} n)) =
      (fun p : ((restr ε U).obj (op n)) × Δ.{u} n => ((p.1.1 : Y.obj (op n)), p.2)) ''
        ((fun p : ((restr ε U).obj (op n)) × Δ.{u} n => mk n p.1 p.2) ⁻¹' O) := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨x, hx, hxe⟩
      have hz : ε.app (op n) z ∈ U := by
        have := augQ_restrQ ε U x
        rw [hxe] at this
        exact this
      refine ⟨(⟨z, hz⟩, t), ?_, rfl⟩
      have : restrQ ε U (mk n (⟨z, hz⟩ : (restr ε U).obj (op n)) t) = restrQ ε U x := hxe.symm ▸ rfl
      change mk n (⟨z, hz⟩ : (restr ε U).obj (op n)) t ∈ O
      rw [restrQ_injective ε U this]
      exact hx
    · rintro ⟨⟨z', t'⟩, hp, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, hp, rfl⟩
  have hemb : IsOpenEmbedding
      (fun p : ((restr ε U).obj (op n)) × Δ.{u} n => ((p.1.1 : Y.obj (op n)), p.2)) :=
    (hU.preimage (ε.app (op n)).hom.continuous).isOpenEmbedding_subtypeVal.prodMap
      IsOpenEmbedding.id
  exact (congrArg IsOpen hset).mpr (hemb.isOpenMap _ (hO.preimage (continuous_mk n)))

lemma range_restrQ (U : Set T) : range (restrQ ε U) = augQ ε ⁻¹' U := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact augQ_restrQ ε U y
  · intro hx
    obtain ⟨n, z, t, rfl⟩ := mk_surjective x
    exact ⟨mk n (⟨z, hx⟩ : (restr ε U).obj (op n)) t, rfl⟩

/-- **`Q (restr ε U) ≃ₜ augQ ε ⁻¹' U`** for open `U`. -/
def restrHomeo {U : Set T} (hU : IsOpen U) : Q (restr ε U) ≃ₜ augQ ε ⁻¹' U :=
  (isOpenEmbedding_restrQ hU).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_restrQ U))

/-- **Weak equivalence over an open set, via the restricted augmented space.** -/
theorem isWeak_restrictPre_augQ_iff {U : Set T} (hU : IsOpen U) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre (augQ ε) U) ↔
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (augQ (restrAug ε U)) := by
  have hcomm : ∀ x, (Homeomorph.refl U) (augQ (restrAug ε U) x) =
      restrictPre (augQ ε) U (restrHomeo hU x) := by
    intro x
    obtain ⟨n, z, t, rfl⟩ := mk_surjective x
    rfl
  constructor
  · exact LocalWeak.isWeak_of_conj _ _ (restrHomeo hU) (Homeomorph.refl U) hcomm
  · intro h
    refine LocalWeak.isWeak_of_conj _ _ (restrHomeo hU).symm (Homeomorph.refl U) (fun y => ?_) h
    have := hcomm ((restrHomeo hU).symm y)
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm

/-- **The realized augmentation is a weak equivalence if it is one over every member of an open
cover of the base closed under intersections.** -/
theorem isWeak_augQ_of_openCover (𝒰 : Set (Set T)) (hopen : ∀ U ∈ 𝒰, IsOpen U)
    (hint : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰) (hcov : ⋃₀ 𝒰 = univ)
    (hw : ∀ (U : Set T) (hU : U ∈ 𝒰), StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (augQ (restrAug ε U))) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (augQ ε) :=
  LocalWeak.isWeak_of_openCover (augQ ε) 𝒰 hopen hint
    (fun U hU => (isWeak_restrictPre_augQ_iff (hopen U hU)).2 (hw U hU)) hcov

end AugRealization

end StableAdams.EtaleHomotopyType
