module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Base change of weak equivalences between fibrations, in any model category

In any model
category, for fibrations `pU : U ⟶ C`, `pV : V ⟶ C` and a weak equivalence `f : U ⟶ V` over `C`,
the induced map `U ×_C A ⟶ V ×_C A` is a weak equivalence for every `a : A ⟶ C`. No fibrancy of
`C` and no properness is assumed; the proof uses only finite limits, the
(trivial cofibration, fibration) factorization, base change of (trivial) fibrations and
two-out-of-three, with all maps the canonical ones over the common base.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- The map `W ×_C A ⟶ U ×_C A` induced by `r : W ⟶ U` over `C`. -/
noncomputable def bcMap {W U B A : C} (r : W ⟶ U) (u : U ⟶ B) (w : W ⟶ B)
    (hw : r ≫ u = w) (a : A ⟶ B) : pullback w a ⟶ pullback u a :=
  pullback.map w a u a r (𝟙 A) (𝟙 B) (by rw [Category.comp_id, hw])
    (by rw [Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
lemma bcMap_fst {W U B A : C} (r : W ⟶ U) (u : U ⟶ B) (w : W ⟶ B)
    (hw : r ≫ u = w) (a : A ⟶ B) : bcMap r u w hw a ≫ pullback.fst u a = pullback.fst w a ≫ r :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma bcMap_snd {W U B A : C} (r : W ⟶ U) (u : U ⟶ B) (w : W ⟶ B)
    (hw : r ≫ u = w) (a : A ⟶ B) : bcMap r u w hw a ≫ pullback.snd u a = pullback.snd w a := by
  rw [bcMap, pullback.lift_snd, Category.comp_id]

/-- `bcMap r` is a base change of `r`. -/
lemma isPullback_bcMap {W U B A : C} (r : W ⟶ U) (u : U ⟶ B) (w : W ⟶ B)
    (hw : r ≫ u = w) (a : A ⟶ B) :
    IsPullback (pullback.fst w a) (bcMap r u w hw a) r (pullback.fst u a) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd u a) (v₂₂ := u) (h₃₁ := a) ?_ (by simp)
    (IsPullback.of_hasPullback u a)
  have e : bcMap r u w hw a ≫ pullback.snd u a = pullback.snd w a := by simp
  rw [e, hw]
  exact IsPullback.of_hasPullback w a

@[reassoc (attr := simp)]
lemma bcMap_comp {W W' U B A : C} (r : W ⟶ W') (r' : W' ⟶ U) (u : U ⟶ B) (w' : W' ⟶ B)
    (w : W ⟶ B) (hw : r ≫ w' = w) (hw' : r' ≫ u = w') (a : A ⟶ B) :
    bcMap r w' w hw a ≫ bcMap r' u w' hw' a = bcMap (r ≫ r') u w (by simp [hw', hw]) a := by
  apply pullback.hom_ext <;> simp

/-- Base change of a trivial fibration along `bcMap` is a trivial fibration. -/
lemma trivialFibrations_bcMap {W U B A : C} (r : W ⟶ U) (hr : trivialFibrations C r)
    (u : U ⟶ B) (w : W ⟶ B) (hw : r ≫ u = w) (a : A ⟶ B) :
    trivialFibrations C (bcMap r u w hw a) :=
  (trivialFibrations C).of_isPullback (isPullback_bcMap r u w hw a) hr

/-- **Base change of a weak equivalence between fibrations over a common base**, in any model
category: the canonical map `U ×_C A ⟶ V ×_C A` is a weak equivalence. -/
theorem weakEquivalence_bcMap_of_fibrations {U V B A : C} (pU : U ⟶ B) (pV : V ⟶ B)
    [Fibration pU] [Fibration pV] (f : U ⟶ V) (hf : f ≫ pV = pU) [WeakEquivalence f]
    (a : A ⟶ B) : WeakEquivalence (bcMap f pV pU hf a) := by
  let φ : U ⟶ pullback pU pV := pullback.lift (𝟙 U) f (by simp [hf])
  let F := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) φ
  have hFp : Fibration F.p := (fibration_iff _).2 F.hp
  have hFiw : WeakEquivalence F.i := (weakEquivalence_iff _).2 F.hi.2
  let r : F.Z ⟶ U := F.p ≫ pullback.fst pU pV
  let s : F.Z ⟶ V := F.p ≫ pullback.snd pU pV
  have hr : Fibration r := by dsimp [r]; infer_instance
  have hs : Fibration s := by dsimp [s]; infer_instance
  have hjr : F.i ≫ r = 𝟙 U := by
    simp only [r, ← Category.assoc, F.fac, φ, pullback.lift_fst]
  have hjs : F.i ≫ s = f := by
    simp only [s, ← Category.assoc, F.fac, φ, pullback.lift_snd]
  have hrw : WeakEquivalence r := by
    have : WeakEquivalence (F.i ≫ r) := by rw [hjr]; infer_instance
    exact weakEquivalence_of_precomp F.i r
  have hsw : WeakEquivalence s := by
    have : WeakEquivalence (F.i ≫ s) := by rw [hjs]; infer_instance
    exact weakEquivalence_of_precomp F.i s
  have hrs : s ≫ pV = r ≫ pU := by simp [r, s, pullback.condition]
  let w : F.Z ⟶ B := r ≫ pU
  have hR : trivialFibrations C (bcMap r pU w rfl a) :=
    trivialFibrations_bcMap r ⟨(fibration_iff r).1 hr, (weakEquivalence_iff r).1 hrw⟩ pU w rfl a
  have hS : trivialFibrations C (bcMap s pV w hrs a) :=
    trivialFibrations_bcMap s ⟨(fibration_iff s).1 hs, (weakEquivalence_iff s).1 hsw⟩ pV w hrs a
  have hju : F.i ≫ w = pU := by simp only [w, ← Category.assoc, hjr, Category.id_comp]
  have e₁ : bcMap F.i w pU hju a ≫ bcMap r pU w rfl a = 𝟙 _ := by
    rw [bcMap_comp]; apply pullback.hom_ext <;> simp [hjr]
  have e₂ : bcMap F.i w pU hju a ≫ bcMap s pV w hrs a = bcMap f pV pU hf a := by
    rw [bcMap_comp]; simp only [hjs]
  have hRw : WeakEquivalence (bcMap r pU w rfl a) := (weakEquivalence_iff _).2 hR.2
  have hSw : WeakEquivalence (bcMap s pV w hrs a) := (weakEquivalence_iff _).2 hS.2
  have hjg : WeakEquivalence (bcMap F.i w pU hju a) := by
    have : WeakEquivalence (bcMap F.i w pU hju a ≫ bcMap r pU w rfl a) := by
      rw [e₁]; infer_instance
    exact weakEquivalence_of_postcomp _ (bcMap r pU w rfl a)
  rw [← e₂]
  infer_instance

/-- The same statement for the literal `pullback.map` over the common base. -/
theorem weakEquivalence_pullbackMap_of_fibrations {U V B A : C} (pU : U ⟶ B) (pV : V ⟶ B)
    [Fibration pU] [Fibration pV] (f : U ⟶ V) (hf : f ≫ pV = pU) [WeakEquivalence f]
    (a : A ⟶ B) :
    WeakEquivalence (pullback.map pU a pV a f (𝟙 A) (𝟙 B) (by rw [Category.comp_id, hf])
      (by rw [Category.comp_id, Category.id_comp])) :=
  weakEquivalence_bcMap_of_fibrations pU pV f hf a

end StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
