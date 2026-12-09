module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SaturatedClass
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.SimplicialSet.OverPullbackPreservesColimits
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of horn inclusions under the simplex test

For `p : X ⟶ B` and `b : Δ[n] ⟶ B`, assume every base change along `p` of a map of standard
simplices over `B` is weak (`SimplexTest p`). Then the base change of every face inclusion
`face T ⊆ Δ[n]` and of every horn inclusion `Λ[n, i] ⊆ Δ[n]` over `B` is weak.

Proof: the facets of `Λ[n, i]` all contain `i`, and every family of faces
containing `i` intersects in a face containing `i` (`face_inter_face`); induct on the number of
faces, gluing along the union pushout (`ProperModelDerivedPullback.subcomplex_union_isPushout`, base-changed through the
colimit-preserving `PB p`) with `SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout`.
-/

open CategoryTheory Limits Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore

variable {X B : SSet.{u}} (p : X ⟶ B)

/-- The simplex test, in base-change form. -/
def SimplexTest : Prop :=
  ∀ ⦃n m : SimplexCategory⦄ (b : SSet.stdSimplex.obj n ⟶ B) (α : m ⟶ n),
    SSetW.IsWeakEquivalence ((PB p).map (Over.homMk (SSet.stdSimplex.map α) rfl :
      Over.mk (SSet.stdSimplex.map α ≫ b) ⟶ Over.mk b))

section Faces

variable {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ B)

/-- The subcomplex `S` over `B`. -/
abbrev OS (S : (Δ[n] : SSet.{u}).Subcomplex) : Over B := Over.mk (S.ι ≫ b)

/-- `S ⊆ Δ[n]` over `B`. -/
abbrev jS (S : (Δ[n] : SSet.{u}).Subcomplex) : OS b S ⟶ Over.mk b := Over.homMk S.ι rfl

/-- `S ⊆ T` over `B`. -/
abbrev jST {S T : (Δ[n] : SSet.{u}).Subcomplex} (h : S ≤ T) : OS b S ⟶ OS b T :=
  Over.homMk (SSet.Subcomplex.homOfLE h) (by simp)

lemma jST_jS {S T : (Δ[n] : SSet.{u}).Subcomplex} (h : S ≤ T) : jST b h ≫ jS b T = jS b S :=
  Over.OverMorphism.ext (SSet.Subcomplex.homOfLE_ι h)

lemma jST_trans {S T U : (Δ[n] : SSet.{u}).Subcomplex} (h : S ≤ T) (h' : T ≤ U) :
    jST b h ≫ jST b h' = jST b (h.trans h') :=
  Over.OverMorphism.ext rfl

/-- Weakness of the base change of a map over `B`. -/
abbrev Wk {Y Z : Over B} (g : Y ⟶ Z) : Prop := SSetW.IsWeakEquivalence ((PB p).map g)

lemma Wk_congr {S T T' : (Δ[n] : SSet.{u}).Subcomplex} (e : T = T') (h : S ≤ T) (h' : S ≤ T')
    (hw : Wk p (jST b h)) : Wk p (jST b h') := by
  subst e; exact hw

variable {p}

/-- Faces with nonempty vertex sets: the base change of `face T ⊆ Δ[n]` is weak. -/
theorem Wk_jS_face (H : SimplexTest p) (T : Finset (Fin (n + 1))) (hT : T.Nonempty) :
    Wk p (jS b (SSet.stdSimplex.face T)) := by
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 :=
    ⟨T.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 hT)).symm⟩
  let e := T.orderIsoOfFin hm
  let iso := SSet.stdSimplex.isoOfRepresentableBy (SSet.stdSimplex.faceRepresentableBy.{u} T m e)
  let α : ⦋m⦌ ⟶ ⦋n⦌ :=
    SimplexCategory.Hom.mk ((OrderHom.Subtype.val (· ∈ T)).comp e.toOrderEmbedding.toOrderHom)
  have hα : iso.hom ≫ (SSet.stdSimplex.face T).ι = SSet.stdSimplex.map α := by ext k x; rfl
  let isoO : Over.mk (SSet.stdSimplex.map α ≫ b) ≅ OS b (SSet.stdSimplex.face T) :=
    Over.isoMk iso (by simp [← hα])
  have hfac : (Over.homMk (SSet.stdSimplex.map α) rfl : Over.mk (SSet.stdSimplex.map α ≫ b) ⟶ Over.mk b) =
      isoO.hom ≫ jS b (SSet.stdSimplex.face T) := Over.OverMorphism.ext hα.symm
  have h := H b α
  rw [hfac, Functor.map_comp] at h
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) h

theorem Wk_jST_face (H : SimplexTest p) {k : Fin (n + 1)} {T : Finset (Fin (n + 1))} (hk : k ∈ T)
    (h : SSet.stdSimplex.face {k} ≤ SSet.stdSimplex.face T) : Wk p (jST b h) := by
  have h1 := Wk_jS_face b H {k} (Finset.singleton_nonempty k)
  have h2 := Wk_jS_face b H T ⟨k, hk⟩
  rw [← jST_jS b h] at h1
  change SSetW.IsWeakEquivalence ((PB p).map (_ ≫ _)) at h1
  rw [Functor.map_comp] at h1
  exact SSetW.IsWeakEquivalence.of_comp_left h2 h1

/-- The union of two subcomplexes is the pushout over their intersection, over `B`, after base
change along `p`. -/
lemma isPushout_PB_union (S T : (Δ[n] : SSet.{u}).Subcomplex) :
    IsPushout ((PB p).map (jST b (inf_le_left : S ⊓ T ≤ S)))
      ((PB p).map (jST b (inf_le_right : S ⊓ T ≤ T)))
      ((PB p).map (jST b (le_sup_left : S ≤ S ⊔ T)))
      ((PB p).map (jST b (le_sup_right : T ≤ S ⊔ T))) := by
  have h0 := ProperModelDerivedPullback.subcomplex_union_isPushout S T
  have h1 : IsPushout (jST b (inf_le_left : S ⊓ T ≤ S)) (jST b (inf_le_right : S ⊓ T ≤ T))
      (jST b (le_sup_left : S ≤ S ⊔ T)) (jST b (le_sup_right : T ≤ S ⊔ T)) :=
    IsPushout.of_map (F := Over.forget B) (by rw [jST_trans, jST_trans]) h0
  exact Functor.map_isPushout (PB p) h1

/-- The union of the faces of a finite family, as a finset supremum. -/
abbrev unionF (𝒯 : Finset (Finset (Fin (n + 1)))) : (Δ[n] : SSet.{u}).Subcomplex :=
  𝒯.sup SSet.stdSimplex.face

lemma face_le_unionF {k : Fin (n + 1)} {𝒯 : Finset (Finset (Fin (n + 1)))} (h𝒯 : 𝒯.Nonempty)
    (hk : ∀ T ∈ 𝒯, k ∈ T) : SSet.stdSimplex.face.{u} {k} ≤ unionF 𝒯 := by
  obtain ⟨T, hT⟩ := h𝒯
  exact ((SSet.stdSimplex.face_le_face_iff _ _).2 (Finset.singleton_subset_iff.2 (hk T hT))).trans
    (Finset.le_sup (f := SSet.stdSimplex.face) hT)

lemma sub_inf_sup_right {Y : SSet.{u}} (a b c : Y.Subcomplex) : (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c := by
  ext m x
  simp only [Subfunctor.max_obj, Subfunctor.min_obj, Set.mem_union, Set.mem_inter_iff]
  tauto

lemma unionF_inf_face (𝒯 : Finset (Finset (Fin (n + 1)))) (T : Finset (Fin (n + 1))) :
    unionF.{u} (𝒯.image (· ∩ T)) = unionF 𝒯 ⊓ SSet.stdSimplex.face T := by
  induction 𝒯 using Finset.induction_on with
  | empty => simp
  | insert U 𝒯 _ ih =>
    simp only [unionF] at ih ⊢
    rw [Finset.image_insert, Finset.sup_insert, Finset.sup_insert, ih, sub_inf_sup_right,
      SSet.stdSimplex.face_inter_face]

/-- **Finite unions of faces containing a vertex `k`**: the base change of `face {k} ⊆ ⋃ 𝒯` is
weak. -/
theorem Wk_unionF (H : SimplexTest p) (k : Fin (n + 1)) :
    ∀ (N : ℕ) (𝒯 : Finset (Finset (Fin (n + 1)))), 𝒯.card ≤ N → 𝒯.Nonempty →
      (∀ T ∈ 𝒯, k ∈ T) → ∀ h : SSet.stdSimplex.face {k} ≤ unionF 𝒯, Wk p (jST b h) := by
  intro N
  induction N with
  | zero => intro 𝒯 hc hne; exact absurd (Finset.card_pos.2 hne) (by omega)
  | succ N ih =>
    intro 𝒯 hc hne hk h
    induction 𝒯 using Finset.induction_on with
    | empty => exact absurd hne (Finset.not_nonempty_empty)
    | insert T 𝒯' hT _ =>
      have hkT : k ∈ T := hk T (Finset.mem_insert_self _ _)
      have hk' : ∀ U ∈ 𝒯', k ∈ U := fun U hU => hk U (Finset.mem_insert_of_mem hU)
      have hc' : 𝒯'.card ≤ N := by
        rw [Finset.card_insert_of_notMem hT] at hc; omega
      have he : unionF (insert T 𝒯') = SSet.stdSimplex.face T ⊔ unionF 𝒯' := Finset.sup_insert
      rcases 𝒯'.eq_empty_or_nonempty with h0 | h0
      · subst h0
        refine Wk_congr p b (by simp) ((SSet.stdSimplex.face_le_face_iff _ _).2
          (Finset.singleton_subset_iff.2 hkT)) h ?_
        exact Wk_jST_face b H hkT _
      · -- the gluing step
        set S := unionF 𝒯'
        have hkS : SSet.stdSimplex.face {k} ≤ S := face_le_unionF h0 hk'
        have hkF : SSet.stdSimplex.face {k} ≤ SSet.stdSimplex.face T :=
          (SSet.stdSimplex.face_le_face_iff _ _).2 (Finset.singleton_subset_iff.2 hkT)
        have hkI : SSet.stdSimplex.face {k} ≤ SSet.stdSimplex.face T ⊓ S := le_inf hkF hkS
        have wS : Wk p (jST b hkS) := ih 𝒯' hc' h0 hk' hkS
        have wF : Wk p (jST b hkF) := Wk_jST_face b H hkT hkF
        have wI : Wk p (jST b hkI) := by
          have hne' : (𝒯'.image (· ∩ T)).Nonempty := h0.image _
          have hk'' : ∀ U ∈ 𝒯'.image (· ∩ T), k ∈ U := by
            intro U hU
            obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hU
            exact Finset.mem_inter.2 ⟨hk' V hV, hkT⟩
          have hcI : (𝒯'.image (· ∩ T)).card ≤ N := (Finset.card_image_le).trans hc'
          refine Wk_congr p b (by rw [unionF_inf_face, inf_comm]) (face_le_unionF hne' hk'') hkI ?_
          exact ih _ hcI hne' hk'' _
        refine Wk_congr p b he.symm (le_sup_of_le_left hkF) h ?_
        have hpo := isPushout_PB_union (p := p) b (SSet.stdSimplex.face T) S
        have hid : IsPushout (𝟙 ((PB p).obj (OS b (SSet.stdSimplex.face {k})))) (𝟙 _) (𝟙 _) (𝟙 _) :=
          IsPushout.of_horiz_isIso ⟨rfl⟩
        have : Mono ((PB p).map (jST b (inf_le_left : SSet.stdSimplex.face T ⊓ S ≤ _))) :=
          PB_map_mono' p _ (show Mono (SSet.Subcomplex.homOfLE
            (inf_le_left : SSet.stdSimplex.face T ⊓ S ≤ SSet.stdSimplex.face T)) by infer_instance)
        refine SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout hid hpo ((PB p).map (jST b hkI))
          ((PB p).map (jST b hkF)) ((PB p).map (jST b hkS)) ((PB p).map (jST b (le_sup_of_le_left hkF)))
          ?_ ?_ ?_ ?_ wI wF wS
        all_goals simp only [Category.id_comp, ← Functor.map_comp, jST_trans]

end Faces

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore
