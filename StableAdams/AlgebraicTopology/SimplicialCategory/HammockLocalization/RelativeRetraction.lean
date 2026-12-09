module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Prism
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.InverseHomotopy
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative retractions with a marked transformation induce weak hammock maps

The abstract part of `finite_tree_hammock_leaf_collapse`.

* `fwdR_eq_deg`: the reduced width-`q` forward column of `f` is the degenerate copy of `fw f`;
* `prism_ι₀`, `prism_ι₁`: for a marked transformation `α : F ⇒ G` (a `TChain` of length one),
  the two ends of the actual prism `prismMap` are `H(F) ≫ post(fw α_Y)` and `H(G) ≫ pre(fw α_X)`;
* `weak_of_transToId`, `weak_of_idToTrans`: if `α : F ⇒ 𝟭` or `α : 𝟭 ⇒ F` has marked components,
  every `H(F) : H(C,W)(X,Y) ⟶ H(C,W)(FX,FY)` is a weak equivalence (prism homotopy, the marked
  pre/postcomposition weak equivalences and two-out-of-three);
* `weak_of_comp_of_comp`: two-out-of-six for the selected weak equivalences;
* `weak_homMap_of_retraction`: for relative functors `r : C ⥤ D`, `j : D ⥤ C` with `j ⋙ r = 𝟭` and
  a marked `α : r ⋙ j ⇒ 𝟭` (or `𝟭 ⇒ r ⋙ j`), every `H(r)` is weak.
-/

open CategoryTheory Simplicial

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.LeafCollapse

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Prism

section TwoOutOfSix

/-- **Two-out-of-six** for the selected weak equivalences. -/
theorem weak_of_comp_of_comp {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    (hfg : SSetW.IsWeakEquivalence (f ≫ g)) (hgh : SSetW.IsWeakEquivalence (g ≫ h)) :
    SSetW.IsWeakEquivalence f := by
  unfold SSetW.IsWeakEquivalence at *
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hfg hgh
  have key : ∀ {α β γ δ : Type _} {a : α → β} {b : β → γ} {c : γ → δ},
      Function.Bijective (b ∘ a) → Function.Bijective (c ∘ b) → Function.Bijective a :=
    fun {_ _ _ _ a b c} hba hcb => by
      have hb : Function.Bijective b := ⟨hcb.injective.of_comp, hba.surjective.of_comp⟩
      exact (Function.Bijective.of_comp_iff' hb a).1 hba
  refine ⟨?_, fun n x => ?_⟩
  · have h1 := hfg.1
    have h2 := hgh.1
    rw [zerothMap_comp] at h1 h2
    exact key h1 h2
  · have h1 := hfg.2 n x
    have h2 := hgh.2 n ((SSet.toTop.map f).hom x)
    rw [homotopyGroupMap_comp] at h1 h2
    exact key h1 h2

end TwoOutOfSix

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-- The reduced width-`q` forward column of `f` is the degenerate copy of the vertex `fw f`. -/
lemma fwdR_eq_deg (q : ℕ) {X Y : C} (f : X ⟶ Y) : fwdR (V := W) q f = deg (fw f) q := by
  apply Subtype.ext
  change norm (colWord W q f) = norm ((restrictQ (toZero q)).mapPath (norm (singleFwd f)))
  rw [norm_restrict_norm]
  rfl

variable (W) in
/-- The chain of length one of a marked transformation `α : F ⇒ G`. -/
def chainOf {F G : C ⥤ C} (α : F ⟶ G) (hF : W ≤ W.inverseImage F) (hG : W ≤ W.inverseImage G)
    (hα : ∀ X, W (α.app X)) : TChain W W 1 :=
  TChain.ofSucc (ComposableArrows.mk₁ α)
    (fun i => by
      match i with
      | ⟨0, _⟩ => exact hF
      | ⟨1, _⟩ => exact hG)
    (fun i X => by
      match i with
      | ⟨0, _⟩ => exact hα X)

section Prism

variable {F G : C ⥤ C} (α : F ⟶ G) (hF : W ≤ W.inverseImage F) (hG : W ≤ W.inverseImage G)
  (hα : ∀ X, W (α.app X))

lemma chainOf_map (X : C) :
    ((chainOf W α hF hG hα).Φ.map (homOfLE (Fin.zero_le 1))).app X = α.app X := rfl

/-- **The vertex-`0` end of the prism** is `H(F) ≫ post(fw α_Y)`. -/
theorem prism_ι₀ (X Y : C) :
    SSet.ι₀ ≫ prismMap (chainOf W α hF hG hα) X Y =
      homMap F hF X Y ≫ post (fw (α.app Y)) (F.obj X) := by
  ext n u
  change prism (chainOf W α hF hG hα) (SSet.stdSimplex.objEquiv (SSet.ι₀.app n u).2) u =
    (RWord.map F hF u).comp (deg (fw (α.app Y)) n.unop.len)
  rw [show SSet.stdSimplex.objEquiv (SSet.ι₀.app n u).2 = cst n.unop.len 0 from simp1_ι₀ u,
    (prism_one (chainOf W α hF hG hα) u).1, ← fwdR_eq_deg]
  rfl

/-- **The vertex-`1` end of the prism** is `H(G) ≫ pre(fw α_X)`. -/
theorem prism_ι₁ (X Y : C) :
    SSet.ι₁ ≫ prismMap (chainOf W α hF hG hα) X Y =
      homMap G hG X Y ≫ pre (fw (α.app X)) (G.obj Y) := by
  ext n u
  change prism (chainOf W α hF hG hα) (SSet.stdSimplex.objEquiv (SSet.ι₁.app n u).2) u =
    (deg (fw (α.app X)) n.unop.len).comp (RWord.map G hG u)
  rw [show SSet.stdSimplex.objEquiv (SSet.ι₁.app n u).2 = cst n.unop.len 1 from simp1_ι₁ u,
    (prism_one (chainOf W α hF hG hα) u).2, ← fwdR_eq_deg]
  rfl

include hα in
/-- The two ends are homotopic after realization. -/
theorem prism_homotopic (X Y : C) :
    (SSet.toTop.map (homMap F hF X Y ≫ post (fw (α.app Y)) (F.obj X))).hom.Homotopic
      (SSet.toTop.map (homMap G hG X Y ≫ pre (fw (α.app X)) (G.obj Y))).hom :=
  KanQuillen.homotopic_of_homotopy (prismMap (chainOf W α hF hG hα) X Y)
    (prism_ι₀ α hF hG hα X Y) (prism_ι₁ α hF hG hα X Y)

end Prism

lemma homMap_id_eq (X Y : C) : homMap (𝟭 C) (W := W) (W' := W) (fun _ _ _ h => h) X Y = 𝟙 _ := by
  ext n u
  exact RWord.map_id u

lemma weak_homMap_of_eq_id {G : C ⥤ C} (hG : W ≤ W.inverseImage G) (h : G = 𝟭 C) (X Y : C) :
    SSetW.IsWeakEquivalence (homMap G hG X Y) := by
  subst h
  rw [homMap_id_eq]
  exact SSetW.isWeakEquivalence_id _

/-- **`α : F ⇒ 𝟭` marked makes every `H(F)` weak.** -/
theorem weak_of_transToId {F : C ⥤ C} (hF : W ≤ W.inverseImage F) (α : F ⟶ 𝟭 C)
    (hα : ∀ X, W (α.app X)) (X Y : C) : SSetW.IsWeakEquivalence (homMap F hF X Y) := by
  have h := prism_homotopic α hF (fun _ _ _ h => h) hα X Y
  rw [homMap_id_eq, Category.id_comp] at h
  have hpre : SSetW.IsWeakEquivalence (pre (fw (α.app X)) Y) := isWeakEquivalence_pre_fw _ (hα X) _
  have hcomp : SSetW.IsWeakEquivalence (homMap F hF X Y ≫ post (fw (α.app Y)) (F.obj X)) :=
    IsWeakHomotopyEquivalence.of_homotopic h.symm hpre
  exact SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_post_fw _ (hα Y) _) hcomp

/-- **`α : 𝟭 ⇒ F` marked makes every `H(F)` weak.** -/
theorem weak_of_idToTrans {F : C ⥤ C} (hF : W ≤ W.inverseImage F) (α : 𝟭 C ⟶ F)
    (hα : ∀ X, W (α.app X)) (X Y : C) : SSetW.IsWeakEquivalence (homMap F hF X Y) := by
  have h := prism_homotopic α (fun _ _ _ h => h) hF hα X Y
  rw [homMap_id_eq, Category.id_comp] at h
  have hpost : SSetW.IsWeakEquivalence (post (fw (α.app Y)) X) :=
    isWeakEquivalence_post_fw _ (hα Y) _
  have hcomp : SSetW.IsWeakEquivalence (homMap F hF X Y ≫ pre (fw (α.app X)) (F.obj Y)) :=
    IsWeakHomotopyEquivalence.of_homotopic h hpost
  exact SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_pre_fw _ (hα X) _) hcomp

section Retraction

variable {D : Type u} [Category.{v} D] {W' : MorphismProperty D} [W'.IsMultiplicative]
  (r : C ⥤ D) (hr : W ≤ W'.inverseImage r) (j : D ⥤ C) (hj : W' ≤ W.inverseImage j)

lemma homMap_comp_eq (X Y : C) :
    homMap r hr X Y ≫ homMap j hj (r.obj X) (r.obj Y) =
      homMap (r ⋙ j) (fun _ _ _ h => hj _ (hr _ h)) X Y := by
  ext n u
  exact (RWord.map_map r hr j hj u).symm

lemma homMap_comp_eq' (c d : D) :
    homMap j hj c d ≫ homMap r hr (j.obj c) (j.obj d) =
      homMap (j ⋙ r) (fun _ _ _ h => hr _ (hj _ h)) c d := by
  ext n u
  exact (RWord.map_map j hj r hr u).symm

/-- **A relative retraction with a marked comparison induces weak hammock maps**: if
`j ⋙ r = 𝟭` and every `H(r ⋙ j)` is weak, then every `H(r)` is weak. -/
theorem weak_homMap_of_weak_comp (hjr : j ⋙ r = 𝟭 D)
    (hw : ∀ X Y : C, SSetW.IsWeakEquivalence (homMap (r ⋙ j) (fun _ _ _ h => hj _ (hr _ h)) X Y))
    (X Y : C) : SSetW.IsWeakEquivalence (homMap r hr X Y) := by
  have hjw : ∀ c d : D, SSetW.IsWeakEquivalence (homMap j hj c d) := fun c d => by
    refine weak_of_comp_of_comp (g := homMap r hr (j.obj c) (j.obj d))
      (h := homMap j hj (r.obj (j.obj c)) (r.obj (j.obj d))) ?_ ?_
    · rw [homMap_comp_eq']
      exact weak_homMap_of_eq_id _ hjr c d
    · rw [homMap_comp_eq]
      exact hw _ _
  have h1 := hw X Y
  rw [← homMap_comp_eq] at h1
  exact SSetW.IsWeakEquivalence.of_comp_left (hjw _ _) h1

include hj in
/-- The case of a marked `α : r ⋙ j ⇒ 𝟭`. -/
theorem weak_homMap_of_retraction (hjr : j ⋙ r = 𝟭 D) (α : r ⋙ j ⟶ 𝟭 C)
    (hα : ∀ X, W (α.app X)) (X Y : C) : SSetW.IsWeakEquivalence (homMap r hr X Y) :=
  weak_homMap_of_weak_comp r hr j hj hjr (weak_of_transToId _ α hα) X Y

include hj in
/-- The case of a marked `α : 𝟭 ⇒ r ⋙ j`. -/
theorem weak_homMap_of_retraction' (hjr : j ⋙ r = 𝟭 D) (α : 𝟭 C ⟶ r ⋙ j)
    (hα : ∀ X, W (α.app X)) (X Y : C) : SSetW.IsWeakEquivalence (homMap r hr X Y) :=
  weak_homMap_of_weak_comp r hr j hj hjr (weak_of_idToTrans _ α hα) X Y

end Retraction

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.LeafCollapse
