module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedReplete
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# All-target class tests: the two test steps and the assembled theorem
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CTest

open SSet FunComplex QCat PW MarkedFun Core

variable {A B : SSet.{u}} [B.Quasicategory] (u : A ⟶ B) (W : Set (A _⦋1⦌))
  (hW : ∀ w ∈ W, IsEquivEdge (SSet.Edge.mk' (u.app _ w)))
  (hbij : ∀ (D : SSet.{u}) [D.Quasicategory], Function.Bijective (classRestrW u W hW D))
  (E : SSet.{u}) [E.Quasicategory]

lemma resW_ι' : resW u W hW E ≫ (markedFun A W E).ι = ProductCone.restr (X := E) u := rfl

include hbij in
/-- **Surjectivity at `D = E^Y`, `Y = E^A_W`**: a map `g : Y → E^B` with `u^* g ≃_J 1_Y`. -/
theorem surj_step : ∃ g : (markedFun A W E : SSet.{u}) ⟶ Fun B E,
    Nonempty (JHomotopy (g ≫ resW u W hW E) (𝟙 _)) := by
  let Y : SSet.{u} := markedFun A W E
  let ι : Y ⟶ Fun A E := (markedFun A W E).ι
  let m0 : Y ⊗ Δ[0] ⟶ Fun A E := fst Y Δ[0] ≫ ι
  let m : (Fun A (Fun Y E)) _⦋0⦌ := swapMap (K := Y) (D := Δ[0]) m0
  have hm : m ∈ (markedFun A W (Fun Y E)).obj (op ⦋0⦌) := by
    refine (swap_mem_iff A W E Y (U := op ⦋0⦌) m0).2 fun k _ => ?_
    have := k.2 0
    rw [vertexAt_zero] at this
    exact this
  have hmk : IsMarked A W (Fun Y E) m := by
    have := hm 0
    rwa [vertexAt_zero] at this
  obtain ⟨c, hc⟩ := (hbij (Fun Y E)).2 ⟨jClass A (Fun Y E) m, m, hmk, rfl⟩
  induction c using Quotient.inductionOn with | h a => ?_
  let F : (Fun B (Fun Y E)) _⦋0⦌ := a.pt
  let F' : B ⊗ Δ[0] ⟶ Fun Y E := F
  have hc' : jClass A (Fun Y E) ((JInv.pre (Fun Y E) u).app _ F) = jClass A (Fun Y E) m :=
    congrArg Subtype.val hc
  rw [jClass_eq_iff_eqRel] at hc'
  have hpm : (JInv.pre (Fun Y E) u).app _ F ∈ (markedFun A W (Fun Y E)).obj (op ⦋0⦌) := fun k => by
    rw [Subsingleton.elim k 0, vertexAt_zero]
    exact pre_marked u W hW (Fun Y E) F
  let pS : (markedFun A W (Fun Y E) : SSet.{u}) _⦋0⦌ := ⟨_, hpm⟩
  let mS : (markedFun A W (Fun Y E) : SSet.{u}) _⦋0⦌ := ⟨m, hm⟩
  have h1 := eqRel_full (isFull_marked A W (Fun Y E)) pS mS hc'
  have h2 := eqRel_map (curryIso A W E Y).inv h1
  let g : Y ⟶ Fun B E := lift (𝟙 Y) (RelNerve.toPt Y) ≫ swapMap (K := B) F'
  refine ⟨g, ?_⟩
  have e1 : (curryIso A W E Y).inv.app _ pS = toV (g ≫ resW u W hW E) := by
    let L : Y ⊗ Δ[0] ⟶ Y := (curryIso A W E Y).inv.app _ pS
    change L = fst Y Δ[0] ≫ g ≫ resW u W hW E
    refine (cancel_mono ι).1 ?_
    change swapMap ((u ▷ Δ[0]) ≫ F') = (fst Y Δ[0] ≫ g ≫ resW u W hW E) ≫ ι
    rw [swapMap_pre, Category.assoc, Category.assoc, resW_ι', ← Category.assoc (fst Y Δ[0]),
      ← eq_fst_comp]
  have e2 : (curryIso A W E Y).inv.app _ mS = toV (𝟙 Y) := by
    let L : Y ⊗ Δ[0] ⟶ Y := (curryIso A W E Y).inv.app _ mS
    change L = fst Y Δ[0] ≫ 𝟙 Y
    refine (cancel_mono ι).1 ?_
    change swapMap m = (fst Y Δ[0] ≫ 𝟙 Y) ≫ ι
    rw [swapMap_swapMap, Category.comp_id]
  obtain ⟨e, he⟩ := eqRel_cast h2 e1 e2
  exact jHomotopy_of_edge _ _ e he

include hbij in
/-- **Injectivity at `D = E^X`, `X = E^B`**: `g u^* ≃_J 1_X`. -/
theorem inj_step (g : (markedFun A W E : SSet.{u}) ⟶ Fun B E) (hA : JHomotopy (g ≫ resW u W hW E) (𝟙 _)) :
    Nonempty (JHomotopy (resW u W hW E ≫ g) (𝟙 (Fun B E))) := by
  let X : SSet.{u} := Fun B E
  let f := resW u W hW E
  let ι := (markedFun A W E).ι
  let p : X ⊗ Δ[0] ⟶ Fun B E := fst X Δ[0] ≫ f ≫ g
  let q : X ⊗ Δ[0] ⟶ Fun B E := fst X Δ[0]
  let P : (Fun B (Fun X E)) _⦋0⦌ := swapMap (K := X) p
  let Q : (Fun B (Fun X E)) _⦋0⦌ := swapMap (K := X) q
  have hPQ : jClass B (Fun X E) P = jClass B (Fun X E) Q := by
    apply (hbij (Fun X E)).1
    apply Subtype.ext
    change jClass A (Fun X E) ((JInv.pre (Fun X E) u).app _ P) = jClass A (Fun X E) ((JInv.pre (Fun X E) u).app _ Q)
    rw [jClass_eq_iff_eqRel]
    have H1 := eqRel_of_jHomotopy (JHomotopy.post (JHomotopy.pre hA f) ι)
    have H2 := eqRel_map (swapIso X A E).hom H1
    refine eqRel_cast H2 ?_ ?_
    · change swapMap (fst X Δ[0] ≫ (f ≫ g ≫ f) ≫ ι) = (u ▷ Δ[0]) ≫ swapMap p
      rw [pre_swapMap]
      congr 1
    · change swapMap (fst X Δ[0] ≫ (f ≫ 𝟙 _) ≫ ι) = (u ▷ Δ[0]) ≫ swapMap q
      rw [pre_swapMap]
      congr 1
  rw [jClass_eq_iff_eqRel] at hPQ
  have H3 := eqRel_map (swapIso B X E).hom hPQ
  obtain ⟨e, he⟩ := eqRel_cast H3 (show swapMap P = toV (f ≫ g) from swapMap_swapMap _)
    (show swapMap Q = toV (𝟙 X) from (swapMap_swapMap q).trans (Category.comp_id _).symm)
  exact jHomotopy_of_edge _ _ e he

end CTest

open CTest SSet QCat MarkedFun in
/-- **All-target class tests give full functor equivalences.** Let `u : A → B`, `B` a quasicategory,
send `W ⊆ A₁` to equivalence edges, and suppose that for every quasicategory `D` precomposition
`[B, D]_J → [A, D]_{J,W}` is bijective. Then for every quasicategory `E` the actual restriction
`u^* : E^B → E^A_W` (whose composite with `E^A_W ⊆ E^A` is precomposition with `u`, strictly natural in
`E` under postcomposition) has a `J`-inverse `g`, and is therefore a categorical equivalence on all full
functor `∞`-categories. -/
theorem all_target_class_tests_full_functor_upgrade {A B : SSet.{u}} [B.Quasicategory] (u : A ⟶ B)
    (W : Set (A _⦋1⦌)) (hW : ∀ w ∈ W, IsEquivEdge (SSet.Edge.mk' (u.app _ w)))
    (hbij : ∀ (D : SSet.{u}) [D.Quasicategory], Function.Bijective (classRestrW u W hW D))
    (E : SSet.{u}) [E.Quasicategory] :
    ∃ g : (markedFun A W E : SSet.{u}) ⟶ Fun B E,
      Nonempty (JHomotopy (g ≫ resW u W hW E) (𝟙 _)) ∧ Nonempty (JHomotopy (resW u W hW E ≫ g) (𝟙 _)) ∧
      JInv.IsCatEquivJ (resW u W hW E) ∧
      resW u W hW E ≫ (markedFun A W E).ι = JInv.pre E u ∧
      ∀ {E' : SSet.{u}} (φ : E ⟶ E'), JInv.pre E u ≫ JInv.post φ A = JInv.post φ B ≫ JInv.pre E' u := by
  obtain ⟨g, ⟨hA⟩⟩ := surj_step u W hW hbij E
  obtain ⟨hB⟩ := inj_step u W hW hbij E g hA
  refine ⟨g, ⟨hA⟩, ⟨hB⟩, JInv.isCatEquivJ_of_jInverse _ _ hA hB, rfl, fun φ => ?_⟩
  ext U x
  rfl

end StableAdams.SectionedFibrationClassification
