module

public import StableAdams.Topology.Homotopy.Excision.TwoCell.Triad
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Excision.TwoCell.PuncturedCellDeformation
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.PairFiveLemma

@[expose] public section

/-!
# The radial comparison isomorphisms of the two-cell excision

`vMap_bijective`: `(D, C) → (D, D \ P)` is bijective on every `π_rel (n + 2)`;
`uMap_bijective`: `(B, A) → (D \ q, D \ (P ∪ q))` is bijective on every `π_rel (n + 2)`.
Both by the pair five lemma (`TwoCellRelativeExcision.relMapHom_bijective_of_five`) from deformation retractions
(`TwoCellRelativeExcision.homotopyGroup_map_bijective_of_deformation`) given by the actual punctured-cell
deformations `CellAttach.H` (`punctured-cell-relative-retraction`).
-/

open Set Metric Topology CategoryTheory Limits
open scoped unitInterval

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

lemma bijective_map_id {X : Type*} [TopologicalSpace X] {x : X} {N : Type*} [DecidableEq N]
    [Nonempty N] (h : ContinuousMap.id X x = x) :
    Function.Bijective (HomotopyGroup.mapHom (N := N) (ContinuousMap.id X) h) := by
  have : ⇑(HomotopyGroup.mapHom (N := N) (ContinuousMap.id X) h) = id := by
    funext a; exact HomotopyGroup.map_id_apply a
  rw [this]; exact Function.bijective_id

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Type u}
  {A B C D : TopCat.{u}}
  {hB : CellAttach (E := E) (K := K) A B} {hC : CellAttach (E := F) (K := PUnit.{u + 1}) A C}
  {iB : B ⟶ D} {iC : C ⟶ D} {sq : IsPushout hB.j hC.j iB iC}
  (a₀ : A) (v : K → E) (hv : ∀ k, ‖v k‖ < 1) (w : PUnit.{u + 1} → F) (hw : ∀ k, ‖w k‖ < 1)

include sq

/-- **`(D, C) ≅ (D, D \ P)`** on relative groups. -/
theorem vMap_bijective (n : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom n (vMap (sq := sq) a₀ v hv)) := by
  have hsub : ∀ k, Function.Bijective (HomotopyGroup.mapHom (N := Fin (k + 1))
      (vMap (sq := sq) a₀ v hv).subspaceMap (vMap (sq := sq) a₀ v hv).subspaceMap_basepoint) := by
    intro k
    let G := attachDC hB hC sq
    refine homotopyGroup_map_bijective_of_deformation
      (Topology.IsEmbedding.inclusion (C_subset_compl_P (sq := sq) v hv)) _
      ⟨G.H v hv, G.continuous_H v hv⟩ (fun z => G.H_zero' v hv z) (fun z => ?_)
      (fun x' => G.H_fix' v hv _ 1 x'.2) (fun t => G.H_fix' v hv _ t ⟨_, rfl⟩)
    exact ⟨⟨_, G.H_one_mem v hv z⟩, rfl⟩
  exact relMapHom_bijective_of_five n _ (bijective_map_id _) (bijective_map_id _).1
    (hsub (n + 1)).2 (hsub n)

lemma iB_injective : Function.Injective iB := (attachDB hB hC sq).j_injective

lemma iB_not_mem_P_of {b : B} (hb : b ∉ hB.punct v hv) : iB b ∉ P (sq := sq) v hv := by
  rintro ⟨k, hk⟩
  apply hb
  refine ⟨k, ?_⟩
  exact iB_injective (sq := sq) (show iB _ = iB b from hk)

lemma iB_punct_mem_P {b : B} (hb : b ∈ hB.punct v hv) : iB b ∈ P (sq := sq) v hv := by
  obtain ⟨k, rfl⟩ := hb
  exact ⟨k, rfl⟩

/-- The deformation of `D \ q` preserves `D \ (P ∪ q)`. -/
lemma H_DB_not_mem_P (z : ((Q (sq := sq) w hw)ᶜ : Set D)) (hz : (z : D) ∉ P (sq := sq) v hv)
    (t : I) : ((attachDB hB hC sq).H w hw (z, t) : D) ∉ P (sq := sq) v hv := by
  by_cases hzB : (z : D) ∈ range iB
  · rw [(attachDB hB hC sq).H_fix' w hw z t hzB]; exact hz
  · have hzΦ : (z : D) ∈ range (attachDB hB hC sq).Φ := by
      rcases (attachDB hB hC sq).cases z with ⟨d, hd⟩ | ⟨b, hb⟩
      · exact ⟨d, hd⟩
      · exact absurd ⟨b, hb⟩ hzB
    have h := (attachDB hB hC sq).H_mem_range_Φ w hw z t hzΦ
    exact fun hP => Set.disjoint_left.1 (P_disjoint_C (sq := sq) v hv) hP
      (range_Φ_DB_subset hB hC sq h)

/-- **`(B, A) ≅ (D \ q, D \ (P ∪ q))`** on relative groups. -/
theorem uMap_bijective (n : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom n (uMap (sq := sq) a₀ v hv w hw)) := by
  have hiB : Topology.IsEmbedding iB := (attachDB hB hC sq).isClosedEmbedding_j.isEmbedding
  -- the absolute part
  have habs : ∀ k, Function.Bijective (HomotopyGroup.mapHom (N := Fin (k + 1))
      (uMap (sq := sq) a₀ v hv w hw).toContinuousMap
      (uMap (sq := sq) a₀ v hv w hw).map_basepoint') := by
    intro k
    let G := attachDB hB hC sq
    refine homotopyGroup_map_bijective_of_deformation
      (hiB.codRestrict ((Q (sq := sq) w hw)ᶜ) fun b => iB_not_mem_Q (sq := sq) w hw b) _
      ⟨G.H w hw, G.continuous_H w hw⟩ (fun z => G.H_zero' w hw z) (fun z => ?_)
      (fun b => G.H_fix' w hw _ 1 ⟨b, rfl⟩) (fun t => G.H_fix' w hw _ t ⟨_, rfl⟩)
    obtain ⟨b, hb⟩ := G.H_one_mem w hw z
    exact ⟨b, Subtype.ext hb⟩
  -- the subspace part, through `B \ P`
  have hsub : ∀ k, Function.Bijective (HomotopyGroup.mapHom (N := Fin (k + 1))
      (uMap (sq := sq) a₀ v hv w hw).subspaceMap
      (uMap (sq := sq) a₀ v hv w hw).subspaceMap_basepoint) := by
    intro k
    let f1 : C(range hB.j, ((hB.punct v hv)ᶜ : Set B)) :=
      ⟨Set.inclusion (hB.range_j_subset v hv), continuous_inclusion _⟩
    have hf1 : Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) f1
        (x := (⟨hB.j a₀, a₀, rfl⟩ : range hB.j))
        (y := ⟨hB.j a₀, hB.range_j_subset v hv ⟨a₀, rfl⟩⟩) rfl) :=
      homotopyGroup_map_bijective_of_deformation
        (Topology.IsEmbedding.inclusion (hB.range_j_subset v hv)) rfl
        ⟨hB.H v hv, hB.continuous_H v hv⟩ (fun z => hB.H_zero' v hv z)
        (fun z => ⟨⟨_, hB.H_one_mem v hv z⟩, rfl⟩)
        (fun x' => hB.H_fix' v hv _ 1 x'.2) (fun t => hB.H_fix' v hv _ t ⟨_, rfl⟩)
    let f2 : C(((hB.punct v hv)ᶜ : Set B), Pq (sq := sq) v hv w hw) :=
      ⟨fun b => ⟨⟨iB b.1, iB_not_mem_Q (sq := sq) w hw b.1⟩, iB_not_mem_P_of (sq := sq) v hv b.2⟩,
        ((iB.hom.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
    have hf2emb : Topology.IsEmbedding f2 :=
      ((hiB.comp Topology.IsEmbedding.subtypeVal).codRestrict ((Q (sq := sq) w hw)ᶜ)
        (fun b => iB_not_mem_Q (sq := sq) w hw b.1)).codRestrict (Pq (sq := sq) v hv w hw)
        (fun b => iB_not_mem_P_of (sq := sq) v hv b.2)
    let G := attachDB hB hC sq
    let H2 : C(Pq (sq := sq) v hv w hw × I, Pq (sq := sq) v hv w hw) :=
      ⟨fun p => ⟨G.H w hw (p.1.1, p.2), H_DB_not_mem_P v hv w hw p.1.1 p.1.2 p.2⟩,
        ((G.continuous_H w hw).comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)).subtype_mk _⟩
    have hf2 : Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) f2
        (x := (⟨hB.j a₀, hB.range_j_subset v hv ⟨a₀, rfl⟩⟩ : ((hB.punct v hv)ᶜ : Set B)))
        (y := ⟨dq (sq := sq) a₀ w hw, dq_mem (sq := sq) a₀ v hv w hw⟩) rfl) := by
      refine homotopyGroup_map_bijective_of_deformation hf2emb rfl H2
        (fun z => Subtype.ext (G.H_zero' w hw z.1)) (fun z => ?_)
        (fun b => Subtype.ext (G.H_fix' w hw _ 1 ⟨b.1, rfl⟩))
        (fun t => Subtype.ext (G.H_fix' w hw _ t ⟨_, rfl⟩))
      obtain ⟨b, hb⟩ := G.H_one_mem w hw z.1
      have hbP : b ∉ hB.punct v hv := by
        intro h
        have := iB_punct_mem_P (sq := sq) v hv h
        change iB b ∈ _ at this
        rw [show iB b = _ from hb] at this
        exact H_DB_not_mem_P v hv w hw z.1 z.2 1 this
      exact ⟨⟨b, hbP⟩, Subtype.ext (Subtype.ext hb)⟩
    have hcomp : ∀ a, HomotopyGroup.mapHom (N := Fin (k + 1))
        (uMap (sq := sq) a₀ v hv w hw).subspaceMap
        (uMap (sq := sq) a₀ v hv w hw).subspaceMap_basepoint a =
          HomotopyGroup.map f2 rfl (HomotopyGroup.map f1 rfl a) := by
      intro a
      rw [HomotopyGroup.mapHom_apply, HomotopyGroup.map_comp_apply]
      exact HomotopyGroup.map_congr (by ext; rfl) _ _ a
    have : ⇑(HomotopyGroup.mapHom (N := Fin (k + 1))
        (uMap (sq := sq) a₀ v hv w hw).subspaceMap
        (uMap (sq := sq) a₀ v hv w hw).subspaceMap_basepoint) =
          HomotopyGroup.map f2 rfl ∘ HomotopyGroup.map f1 rfl := funext hcomp
    rw [this]
    exact hf2.comp hf1
  exact relMapHom_bijective_of_five n _ (habs (n + 1)) (habs n).1 (hsub (n + 1)).2 (hsub n)

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell
