module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Continuity
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.HomotopyClassQuotient
public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.KanComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointBijective
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.PiZeroPiOne
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riou's weak-equivalence predicate `W` on maps of simplicial sets

Adapted from `SSet.KanComplex.W` in J. Riou's `topcat-model-category`, revision `6c0c356`,
`TopCatModelCategory/SSet/KanComplexW.lean`:
`W f` holds when the source and target are Kan complexes, the induced functor
`mapFundamentalGroupoid f` of fundamental groupoids is an equivalence, and all the induced maps
`mapπ f n x y h` of pointed homotopy sets are bijective.

* `isEquivalence_mapFundamentalGroupoid_iff`, `W_iff`, `W_iff'` (Riou's `W_iff`, in
  `TopCatModelCategory/SSet/FundamentalGroupoidPiOne.lean`);
* `W.comp`, `W.of_postcomp`, `W.of_precomp` and the `HasTwoOutOfThreeProperty` instance.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra

universe u

set_option autoImplicit false

namespace StableAdams.GammaSpaceHomotopyTheory.Models.Riou

open SSet StableAdams.GammaSpaceHomotopyTheory.Models.Riou.FundamentalGroupoid

/-- Adapted from `SSet.KanComplex.W` (Riou `6c0c356`, `TopCatModelCategory/SSet/KanComplexW.lean`).
(`KanComplex X` is Mathlib's abbreviation for `IsFibrant X` in the Quillen structure.) -/
def W : MorphismProperty SSet.{u} := fun X Y f ↦
  ∃ (_ : KanComplex X) (_ : KanComplex Y),
    (mapFundamentalGroupoid f).IsEquivalence ∧
      ∀ (n : ℕ) (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y),
        Function.Bijective (mapπ f n x y h)

variable {X Y Z : SSet.{u}} {f : X ⟶ Y}

lemma W.mk [KanComplex X] [KanComplex Y] (h₀₁ : (mapFundamentalGroupoid f).IsEquivalence)
    (h : ∀ (n : ℕ) (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y),
      Function.Bijective (mapπ f n x y h)) : W f :=
  ⟨inferInstance, inferInstance, h₀₁, h⟩

lemma W.isFibrant_src (hf : W f) : KanComplex X := hf.choose

lemma W.isFibrant_tgt (hf : W f) : KanComplex Y := hf.choose_spec.choose

lemma W.bijective (hf : W f) (n : ℕ) (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y) :
    Function.Bijective (mapπ f n x y h) :=
  hf.choose_spec.choose_spec.2 n x y h

lemma W.isEquivalence [KanComplex X] [KanComplex Y] (hf : W f) :
    (mapFundamentalGroupoid f).IsEquivalence :=
  hf.choose_spec.choose_spec.1

lemma bijective_mapπ_one_iff [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (x : X _⦋0⦌) :
    Function.Bijective (mapπ f 1 x _ rfl) ↔
      Function.Bijective (fun (φ : (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨x⟩) =>
        (mapFundamentalGroupoid f).map φ) :=
  bijective_iff_of_conj (piOneEquiv x) (piOneEquiv (f.app _ x)) (piOneEquiv_naturality f x)

/-- **The fundamental-groupoid clause** (Riou's `isEquivalence_mapFundamentalGroupoid_iff`). -/
theorem isEquivalence_mapFundamentalGroupoid_iff [KanComplex X] [KanComplex Y] (f : X ⟶ Y) :
    (mapFundamentalGroupoid f).IsEquivalence ↔
      Function.Bijective (mapπ₀ f) ∧
        ∀ (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y), Function.Bijective (mapπ f 1 x y h) := by
  set F := mapFundamentalGroupoid f
  constructor
  · intro hF
    refine ⟨⟨fun a b hab => ?_, fun b => ?_⟩, fun x y h => ?_⟩
    · induction a with | mk x =>
      induction b with | mk x' =>
      rw [mapπ₀_mk, mapπ₀_mk, π₀_mk_eq_iff] at hab
      obtain ⟨φ⟩ := hab
      exact (π₀_mk_eq_iff x x').2 ⟨F.preimage φ⟩
    · induction b with | mk y =>
      refine ⟨π₀.mk (F.objPreimage ⟨y⟩).pt, ?_⟩
      rw [mapπ₀_mk, π₀_mk_eq_iff]
      exact ⟨(F.objObjPreimageIso ⟨y⟩).hom⟩
    · subst h
      rw [bijective_mapπ_one_iff]
      exact (Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _
  · rintro ⟨h₀, h₁⟩
    have hEnd (x : FundamentalGroupoid X) :
        Function.Bijective (fun (φ : x ⟶ x) => F.map φ) := by
      obtain ⟨x⟩ := x
      exact (bijective_mapπ_one_iff f x).1 (h₁ x _ rfl)
    have : F.Faithful := ⟨fun {a b} g g' hgg' => by
      have : F.map (g ≫ inv g') = F.map (𝟙 a) := by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_inv, hgg',
          IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
      have h2 := (hEnd a).1 this
      rw [IsIso.comp_inv_eq, Category.id_comp] at h2
      exact h2⟩
    have hconn (a b : FundamentalGroupoid X) (φ : F.obj a ⟶ F.obj b) : Nonempty (a ⟶ b) := by
      obtain ⟨a⟩ := a
      obtain ⟨b⟩ := b
      have : mapπ₀ f (π₀.mk a) = mapπ₀ f (π₀.mk b) := by
        rw [mapπ₀_mk, mapπ₀_mk, π₀_mk_eq_iff]; exact ⟨φ⟩
      exact (π₀_mk_eq_iff a b).1 (h₀.1 this)
    have : F.Full := ⟨fun {a b} φ => by
      obtain ⟨e⟩ := hconn a b φ
      obtain ⟨g, hg⟩ := (hEnd a).2 (φ ≫ F.map (inv e))
      change F.map g = _ at hg
      refine ⟨g ≫ e, ?_⟩
      rw [CategoryTheory.Functor.map_comp, hg, Category.assoc,
        ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id]⟩
    have : F.EssSurj := ⟨fun y => by
      obtain ⟨y⟩ := y
      obtain ⟨a, ha⟩ := h₀.2 (π₀.mk y)
      induction a with | mk x =>
      rw [mapπ₀_mk, π₀_mk_eq_iff] at ha
      obtain ⟨φ⟩ := ha
      exact ⟨⟨x⟩, ⟨(Groupoid.isoEquivHom _ _).symm φ⟩⟩⟩
    exact { }

/-- **Homotopy-set test for `W`** (Riou's `W_iff`): for a map of Kan complexes, `W f` iff `π₀ f`
is bijective and every `π_{n+1}(f, x) : π_{n+1}(X, x) → π_{n+1}(Y, y)` (`f x = y`) is bijective. -/
theorem W_iff [KanComplex X] [KanComplex Y] (f : X ⟶ Y) :
    W f ↔ Function.Bijective (mapπ₀ f) ∧
      ∀ (n : ℕ) (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y),
        Function.Bijective (mapπ f (n + 1) x y h) := by
  constructor
  · intro hf
    exact ⟨((isEquivalence_mapFundamentalGroupoid_iff f).1 hf.isEquivalence).1,
      fun _ ↦ hf.bijective _⟩
  · rintro ⟨hf₀, hf⟩
    apply W.mk
    · rw [isEquivalence_mapFundamentalGroupoid_iff]
      exact ⟨hf₀, fun x y h ↦ hf 0 x y h⟩
    · rintro (_ | n)
      · intro x y h
        rw [bijective_mapπ_zero_iff]
        exact hf₀
      · exact hf _

/-- The homotopy-set test with the target base point `f x` itself. -/
theorem W_iff' [KanComplex X] [KanComplex Y] (f : X ⟶ Y) :
    W f ↔ Function.Bijective (mapπ₀ f) ∧
      ∀ (n : ℕ) (x : X _⦋0⦌), Function.Bijective (mapπ f (n + 1) x _ rfl) := by
  rw [W_iff]
  refine and_congr Iff.rfl ⟨fun h n x => h n x _ rfl, fun h n x y hxy => ?_⟩
  subst hxy
  exact h n x

/-! ### The calculus of `W` -/

lemma mapπ_comp_eq [KanComplex X] (g : Y ⟶ Z) (n : ℕ) (x : X _⦋0⦌) :
    mapπ (f ≫ g) n x _ rfl = mapπ g n (f.app _ x) _ rfl ∘ mapπ f n x _ rfl := by
  funext a
  rw [Function.comp_apply, mapπ_mapπ]
  rfl

lemma mapπ₀_comp_eq (g : Y ⟶ Z) : mapπ₀ (f ≫ g) = mapπ₀ g ∘ mapπ₀ f := by
  funext a
  rw [Function.comp_apply, mapπ₀_comp_apply]

variable (f) (g : Y ⟶ Z)

lemma W.comp (hf : W f) (hg : W g) : W (f ≫ g) := by
  have := hf.isFibrant_src
  have := hf.isFibrant_tgt
  have := hg.isFibrant_tgt
  rw [W_iff'] at hf hg ⊢
  refine ⟨?_, fun n x => ?_⟩
  · rw [mapπ₀_comp_eq]; exact hg.1.comp hf.1
  · rw [mapπ_comp_eq]; exact (hg.2 n _).comp (hf.2 n x)

lemma W.of_postcomp (hg : W g) (hfg : W (f ≫ g)) : W f := by
  have := hg.isFibrant_src
  have := hg.isFibrant_tgt
  have := hfg.isFibrant_src
  rw [W_iff'] at hg hfg ⊢
  refine ⟨?_, fun n x => ?_⟩
  · rw [mapπ₀_comp_eq] at hfg
    exact (Function.Bijective.of_comp_iff' hg.1 _).1 hfg.1
  · have := hfg.2 n x
    rw [mapπ_comp_eq] at this
    exact (Function.Bijective.of_comp_iff' (hg.2 n _) _).1 this

lemma W.of_precomp (hf : W f) (hfg : W (f ≫ g)) : W g := by
  have := hf.isFibrant_src
  have := hf.isFibrant_tgt
  have := hfg.isFibrant_tgt
  rw [W_iff'] at hf hfg ⊢
  have hg₀ : Function.Bijective (mapπ₀ g) := by
    have := hfg.1
    rw [mapπ₀_comp_eq] at this
    exact (Function.Bijective.of_comp_iff _ hf.1).1 this
  refine ⟨hg₀, fun n y => ?_⟩
  obtain ⟨a, ha⟩ := hf.1.2 (π₀.mk y)
  induction a with | mk x =>
  rw [mapπ₀_mk] at ha
  have hx : Function.Bijective (mapπ g (n + 1) (f.app _ x) _ rfl) := by
    have := hfg.2 n x
    rw [mapπ_comp_eq] at this
    exact (Function.Bijective.of_comp_iff _ (hf.2 n x)).1 this
  exact bijective_riou_mapπ_of_π₀ g (n + 1) ha hx

lemma W.postcomp_iff (hg : W g) : W (f ≫ g) ↔ W f :=
  ⟨fun hfg ↦ W.of_postcomp _ _ hg hfg, fun hf ↦ W.comp _ _ hf hg⟩

lemma W.precomp_iff (hf : W f) : W (f ≫ g) ↔ W g :=
  ⟨fun hfg ↦ W.of_precomp _ _ hf hfg, fun hg ↦ W.comp _ _ hf hg⟩

/-- Two-out-of-three for `W`. -/
instance : W.{u}.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := W.comp f g hf hg
  of_postcomp f g hg hfg := W.of_postcomp f g hg hfg
  of_precomp f g hf hfg := W.of_precomp f g hf hfg

lemma mapπ_of_eq_id {φ : X ⟶ X} (hφ : φ = 𝟙 X) (n : ℕ) (x : X _⦋0⦌) (h : φ.app _ x = x)
    (p : π n X x) : mapπ φ n x x h p = p := by
  subst hφ
  obtain ⟨z, rfl⟩ := π.mk_surjective p
  rfl

/-- An isomorphism of Kan complexes satisfies `W`. -/
lemma W.of_iso [KanComplex X] [KanComplex Y] (e : X ≅ Y) : W e.hom := by
  rw [W_iff']
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨mapπ₀ e.inv, fun a => ?_, fun b => ?_⟩,
    fun n x => Function.bijective_iff_has_inverse.2
      ⟨mapπ e.inv (n + 1) (e.hom.app _ x) x (by simp), fun a => ?_, fun b => ?_⟩⟩
  · rw [← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply]
  · rw [← mapπ₀_comp_apply, e.inv_hom_id, mapπ₀_id_apply]
  · rw [mapπ_mapπ]
    exact mapπ_of_eq_id e.hom_inv_id _ _ _ a
  · rw [mapπ_mapπ]
    exact mapπ_of_eq_id e.inv_hom_id _ _ _ b

end StableAdams.GammaSpaceHomotopyTheory.Models.Riou
