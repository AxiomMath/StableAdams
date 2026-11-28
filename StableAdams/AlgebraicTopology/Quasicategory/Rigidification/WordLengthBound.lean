module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.Graph
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizationUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `𝔖` of an arbitrary map does not increase normal-word length

* `normB_normal_push_length`: for a normal bead `b` and any `g : K ⟶ K'`, the normal form of the
  pushed flagged simplex `(g b.τ, b.F)` has at most one bead (the flag is flanked with full top,
  so there is no interior joint and the Eilenberg–Zilber step returns at most one bead);
* **`rigLen_le_of_map`**: `rigLen K' q ((𝔖 g)_q f) ≤ rigLen K q f` for every `g : K ⟶ K'`;
* `Fl_le_of_len_le`: a length-nonincreasing functor maps `Fl _ m` into `Fl _ m`;
* **`Fl_le_rigS_any`**: `(𝔖 g)_q` carries the graph into the graph, for every `g`.

This gives the inputs `hj`, `hs` of `star_of_graph` (`g = wAtt0`, `g = jL`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
  StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

section Bead

variable {K K' : SSet.{u}} {q : ℕ}

lemma mkB_length_le {m : ℕ} (τ : K _⦋m⦌) (F : Fl m q) : (mkB m τ F).length ≤ 1 := by
  cases m <;> simp [mkB]

lemma ezB_length_le {n : ℕ} (σ : K _⦋n⦌) (F : Fl n q) : (ezB σ F).length ≤ 1 := by
  unfold ezB
  exact mkB_length_le _ _

/-- A flanked flag has no interior joint. -/
lemma intJ_empty_of_bot {n : ℕ} (F : Fl n q) (h : F.bot = {0, Fin.last n}) :
    ¬ F.intJ.Nonempty := by
  rintro ⟨t, ht⟩
  rw [Fl.mem_intJ, h] at ht
  obtain ⟨ht, h1, h2⟩ := ht
  rcases Finset.mem_insert.1 ht with rfl | ht
  · simp at h1
  · rw [Finset.mem_singleton.1 ht] at h2
    simp at h2

/-- **A normal bead pushes forward to at most one bead.** -/
lemma normB_normal_push_length (g : K ⟶ K') (b : NB K q) (hb : b.Normal) :
    (normB (b.m + 1) (g.app _ b.τ) b.F).length ≤ 1 := by
  rw [normB_ez _ _ hb.2.2 (intJ_empty_of_bot _ hb.2.1)]
  exact ezB_length_le _ _

lemma flatMap_length_le (g : K ⟶ K') (l : List (NB K q)) (h : ∀ b ∈ l, b.Normal) :
    (l.flatMap (fun b => normB (b.m + 1) (g.app _ b.τ) b.F)).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := normB_normal_push_length g b (h b List.mem_cons_self)
    have h2 := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    omega

/-- The normal-form length of an image under `𝔖 g`, on hom simplices. -/
lemma nf_rigMap_length_le (g : K ⟶ K') (x y : K _⦋0⦌)
    (w : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).obj (op ⦋q⦌)) :
    ((nfF q).map (X := mkO K' q (g.app _ x)) (Y := mkO K' q (g.app _ y))
        (((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) w)).length ≤
      ((nfF q).map (X := mkO K q x) (Y := mkO K q y) w).length := by
  obtain ⟨l', rfl⟩ := (nfEquiv q x y).surjective w
  obtain ⟨l, hn, h⟩ := l'
  change ((nfF q).map (X := mkO K' q (g.app _ x)) (Y := mkO K' q (g.app _ y))
      (((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) (rz l x y h))).length ≤
    ((nfF q).map (X := mkO K q x) (Y := mkO K q y) (rz l x y h)).length
  rw [nfF_rigMap g l x y h, nfF_rz l x y h hn]
  exact flatMap_length_le g l hn

/-- **`𝔖 g` does not increase lengths**, for an arbitrary map `g`. -/
theorem rigLen_le_of_map (g : K ⟶ K') {X Y : Deg (RigS K) q} (f : X ⟶ Y) :
    (rigLen K' q).len ((degFun (rigS g) q).map f) ≤ (rigLen K q).len f := by
  rw [rigLen_eq, rigLen_eq]
  exact nf_rigMap_length_le g (dv X) (dv Y) f

end Bead

section Functors

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (LC : FreeLen C) (LD : FreeLen D)

/-- **A length-nonincreasing functor maps `Fl _ m` into `Fl _ m`.** -/
lemma Fl_le_of_len_le (F : C ⥤ D) (hF : ∀ {x y : C} (f : x ⟶ y), LD.len (F.map f) ≤ LC.len f)
    (m : ℕ) : Fl LC m ≤ (Fl LD m).preimage (nerveMap F) := by
  intro U σ hσ
  obtain ⟨d, rfl⟩ := RigidificationCubeFiltration.simplex_op U
  show LD.len (F.map (ar (n := d) σ 0 (Fin.last d) (Fin.zero_le _))) ≤ m
  exact (hF _).trans hσ

end Functors

/-- **`(𝔖 g)_q` carries `Fl _ m` into `Fl _ m`**, for an arbitrary map `g`. -/
theorem Fl_le_rigS_any {K K' : SSet.{u}} (g : K ⟶ K') (q m : ℕ) :
    Fl (rigLen K q) m ≤ (Fl (rigLen K' q) m).preimage (nerveMap (degFun (rigS g) q)) :=
  Fl_le_of_len_le (rigLen K q) (rigLen K' q) _ (fun f => rigLen_le_of_map g f) m

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **(G1), input `hj` of `star_of_graph`.** -/
theorem hj_graph (q : ℕ) : Fl (rigLen (SA X W) q) 1 ≤
    (Fl (rigLen (SV X W) q) 1).preimage (nerveMap (degFun (rigS (TotalMarkingReduction.wAtt0 X W)) q)) :=
  Fl_le_rigS_any _ q 1

/-- **(G1), input `hs` of `star_of_graph`.** -/
theorem hs_graph (q : ℕ) : Fl (rigLen (SB X W) q) 1 ≤
    (Fl (rigLen (SD X W) q) 1).preimage (nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q)) :=
  Fl_le_rigS_any _ q 1

end StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout
