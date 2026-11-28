module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.IntervalFaceAttachment
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.NecklaceReduction
public import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Span
import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionInnerAnodyne
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornFiltration
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.SpineInclusion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The spine of a necklace is inner anodyne, and Membership II for necklaces

For a necklace shape `S` with `N = k + 1`:

* `NS S ⊆ Δ[N]`: the simplices not straddling a joint, and `neck S ≅ NS S` (`toNS`, `fromNS`);
* `IsBead`, `beads`: the intervals between consecutive joints; distinct beads meet in at most one
  vertex (`bead_inter`);
* **`spine_neck_ia`**: `Sp[N] ↪ NS S` is inner anodyne (attach the beads one at a time, each along
  its spine, `attach_bead`);
* `wcontr_mr_simplex`: `Map^R_{Δ[N]}(0, N)` is a point in each degree;
* **`replMapR_neck`**: `Map^R_{L(neck S)}(ℓ α, ℓ ω)` is weakly contractible (the inner anodyne span
  `neck S ← Sp[N] → Δ[N]`, `wcontr_L_of_span`), hence **`replMapR_all`**: `ReplMapR` holds;
* **`uE_t2_of_gadget`**: L3b for every quasicategory from `ReplGadget` alone.
-/

open CategoryTheory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open SSet SSet.stdSimplex StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.OrdJoin StableAdams.SectionedFibrationClassification.FaceFill
open StableAdams.SectionedFibrationClassification.MarkedY (mem_Sp edgeSet)
open StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

/-! ### `Map^R_{Δ[N]}(0, N)` -/

/-- The vertex `v` of `Δ[N]`. -/
abbrev dv (N : ℕ) (v : Fin (N + 1)) : (Δ[N] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋N⦌ v)

lemma mrN_val {N k : ℕ} (σ : (MR (Δ[N] : SSet.{u}) (dv N 0) (dv N (Fin.last N))).obj (op ⦋k⦌))
    (i : Fin (k + 2)) : (σ.1 : (Δ[N] : SSet.{u}) _⦋k + 1⦌) i =
      if i = Fin.last (k + 1) then Fin.last N else 0 := by
  induction i using Fin.lastCases with
  | last =>
    rw [ite_eq_left rfl]
    exact congrArg (fun v : (Δ[N] : SSet.{u}) _⦋0⦌ => v 0) σ.2.2
  | cast i =>
    rw [ite_eq_right (Fin.castSucc_ne_last i)]
    have h := congrArg (fun v : (Δ[N] : SSet.{u}) _⦋k⦌ => v i) σ.2.1
    change (σ.1 : (Δ[N] : SSet.{u}) _⦋k + 1⦌) ((Fin.last _).succAbove i) = _ at h
    rw [Fin.succAbove_last] at h
    exact h

instance mrN_subsingleton (N k : ℕ) :
    Subsingleton ((MR (Δ[N] : SSet.{u}) (dv N 0) (dv N (Fin.last N))).obj (op ⦋k⦌)) :=
  ⟨fun σ σ' => Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by rw [mrN_val, mrN_val])⟩

/-- The extreme-vertex map `[k + 1] → [N]`. -/
def exH (N k : ℕ) : ⦋k + 1⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom ⟨fun i => if i = Fin.last (k + 1) then Fin.last N else 0, fun i j hij => by
    dsimp only
    by_cases hj : j = Fin.last (k + 1)
    · rw [ite_eq_left hj]; exact Fin.le_last _
    · have hi : i ≠ Fin.last (k + 1) := fun e => hj (le_antisymm (Fin.le_last _) (e ▸ hij))
      rw [ite_eq_right hi, ite_eq_right hj]⟩

/-- The unique simplex of `Map^R_{Δ[N]}(0, N)` in degree `k`. -/
def mrNPt (N k : ℕ) : (MR (Δ[N] : SSet.{u}) (dv N 0) (dv N (Fin.last N))).obj (op ⦋k⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (exH N k), by
    constructor
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      change (exH N k).toOrderHom ((Fin.last _).succAbove i) = 0
      rw [Fin.succAbove_last]
      exact ite_eq_right (Fin.castSucc_ne_last i)
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      change (exH N k).toOrderHom (Fin.last _) = Fin.last N
      exact ite_eq_left rfl⟩

/-- **`Map^R_{Δ[N]}(0, N)` is weakly contractible.** -/
theorem wcontr_mr_simplex (N : ℕ) : WContr (MR (Δ[N] : SSet.{u}) (dv N 0) (dv N (Fin.last N))) := by
  have : IsIso (toPt (MR (Δ[N] : SSet.{u}) (dv N 0) (dv N (Fin.last N)))) := by
    have : ∀ U, IsIso ((toPt (MR (Δ[N] : SSet.{u}) (dv N 0) (dv N (Fin.last N)))).app U) :=
      fun U => by
        obtain ⟨k⟩ := U
        induction k using SimplexCategory.rec with
        | _ k =>
        refine (isIso_iff_bijective _).2 ⟨fun σ σ' _ => Subsingleton.elim σ σ', fun z => ?_⟩
        exact ⟨mrNPt N k, @Subsingleton.elim _ (stdSimplex_zero_subsingleton _) _ _⟩
    exact NatIso.isIso_of_isIso_app _
  exact SSetW.isWeakEquivalence_of_isIso _

/-! ### The necklace as a subcomplex of `Δ[N]` -/

/-- **The necklace as a subcomplex** `NS S ⊆ Δ[N]`. -/
def NS (S : NShape) : (Δ[S.N] : SSet.{u}).Subcomplex where
  obj U := {x | NOk S (objEquiv x)}
  map θ x hx := hx.comp θ.unop

/-- `neck S ⟶ NS S`. -/
def toNS (S : NShape) : neck.{u} S ⟶ (NS.{u} S : SSet.{u}) where
  app U := ↾fun a => ⟨objEquiv.symm a.g, a.ok⟩
  naturality _ _ _ := rfl

/-- `NS S ⟶ neck S`. -/
def fromNS (S : NShape) : (NS.{u} S : SSet.{u}) ⟶ neck.{u} S where
  app U := ↾fun z => ⟨objEquiv z.1, z.2⟩
  naturality _ _ _ := rfl

instance isIso_fromNS (S : NShape) : IsIso (fromNS.{u} S) :=
  ⟨⟨toNS S, rfl, rfl⟩⟩

/-! ### Beads -/

section Beads

variable {k : ℕ} (J : Finset (Fin (k + 2)))

/-- A bead `{a, …, a + d}`: consecutive joints. -/
def IsBead (p : ℕ × ℕ) : Prop :=
  1 ≤ p.2 ∧ ∃ h : p.1 + p.2 ≤ k + 1, (⟨p.1, by omega⟩ : Fin (k + 2)) ∈ J ∧
    (⟨p.1 + p.2, by omega⟩ : Fin (k + 2)) ∈ J ∧ ∀ c ∈ J, ¬ (p.1 < c.val ∧ c.val < p.1 + p.2)

open Classical in
/-- The beads. -/
noncomputable def beads : Finset (ℕ × ℕ) :=
  (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (IsBead J)

lemma mem_beads {p : ℕ × ℕ} : p ∈ beads J ↔ IsBead J p := by
  classical
  unfold beads
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have h' := h
    obtain ⟨h1, h2, -⟩ := h'
    exact ⟨⟨by omega, by omega⟩, h⟩

/-- **Distinct beads meet in at most one vertex.** -/
lemma bead_inter {p q : ℕ × ℕ} (hp : IsBead J p) (hq : IsBead J q) (hpq : p ≠ q)
    {v w : Fin (k + 2)} (hvp : v ∈ ivSet k p.1 p.2) (hvq : v ∈ ivSet k q.1 q.2)
    (hwp : w ∈ ivSet k p.1 p.2) (hwq : w ∈ ivSet k q.1 q.2) : v = w := by
  obtain ⟨hp1, hp2, hpa, hpb, hpn⟩ := hp
  obtain ⟨hq1, hq2, hqa, hqb, hqn⟩ := hq
  rw [mem_ivSet] at hvp hvq hwp hwq
  have h1 := hpn _ hqa
  have h2 := hpn _ hqb
  have h3 := hqn _ hpa
  have h4 := hqn _ hpb
  simp only at h1 h2 h3 h4
  apply Fin.ext
  by_contra hne
  apply hpq
  ext <;> omega

end Beads

/-! ### Simplices with a single vertex lie in the spine -/

lemma mem_Sp_of_const {k : ℕ} {U : SimplexCategoryᵒᵖ} (z : (Δ[k + 1] : SSet.{u}).obj U)
    (v : Fin (k + 2)) (hz : ∀ w ∈ vset z, w = v) : z ∈ (MarkedY.Sp.{u} (k + 1)).obj U := by
  rw [mem_Sp]
  by_cases hl : v = Fin.last (k + 1)
  · refine ⟨Fin.last k, fun t ht => ?_⟩
    rw [hz t ht, hl]
    simp [edgeSet]
  · refine ⟨v.castPred hl, fun t ht => ?_⟩
    rw [hz t ht]
    simp [edgeSet]

/-! ### The filtration -/

section Filt

variable {k : ℕ} (J : Finset (Fin (k + 2)))

/-- The bead faces of a family. -/
def bF (W : Finset (ℕ × ℕ)) : (Δ[k + 1] : SSet.{u}).Subcomplex :=
  W.sup fun p => face (ivSet k p.1 p.2)

lemma mem_bF {W : Finset (ℕ × ℕ)} {U : SimplexCategoryᵒᵖ} (z : (Δ[k + 1] : SSet.{u}).obj U) :
    z ∈ (bF.{u} W).obj U ↔ ∃ p ∈ W, vset z ⊆ ivSet k p.1 p.2 := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    change z ∈ (⊥ : (Δ[k + 1] : SSet.{u}).Subcomplex).obj U ↔ _
    simp
  | insert p W hp ih =>
    unfold bF at ih ⊢
    rw [Finset.sup_insert]
    change z ∈ (face (ivSet k p.1 p.2)).obj U ∨
      z ∈ (W.sup (fun q => face (ivSet k q.1 q.2)) : (Δ[k + 1] : SSet.{u}).Subcomplex).obj U ↔ _
    rw [ih]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨p, Finset.mem_insert_self _ _, h⟩
      · exact ⟨q, Finset.mem_insert_of_mem hq, h⟩
    · rintro ⟨q, hq, h⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

/-- **Attaching a family of beads to the spine is inner anodyne.** -/
theorem spine_beads_ia (W : Finset (ℕ × ℕ)) (hW : W ⊆ beads J) :
    innerAnodyneExtensions (Subcomplex.homOfLE (le_sup_left : MarkedY.Sp.{u} (k + 1) ≤
      MarkedY.Sp.{u} (k + 1) ⊔ bF.{u} W)) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    have e : MarkedY.Sp.{u} (k + 1) ⊔ bF.{u} (∅ : Finset (ℕ × ℕ)) = MarkedY.Sp.{u} (k + 1) := by
      rw [show bF.{u} (∅ : Finset (ℕ × ℕ)) = (⊥ : (Δ[k + 1] : SSet.{u}).Subcomplex) from rfl,
        sup_bot_eq]
    rw [homOfLE_congr innerAnodyneExtensions rfl e _ le_rfl, Subcomplex.homOfLE_refl]
    exact innerAnodyneExtensions.id_mem _
  | insert p W hp ih =>
    have hW' : W ⊆ beads J := (Finset.subset_insert _ _).trans hW
    have hpb : IsBead J p := (mem_beads J).1 (hW (Finset.mem_insert_self _ _))
    obtain ⟨hp1, hp2, -⟩ := hpb
    have e : MarkedY.Sp.{u} (k + 1) ⊔ bF.{u} (insert p W) =
        (MarkedY.Sp.{u} (k + 1) ⊔ bF.{u} W) ⊔ face (ivSet k p.1 p.2) := by
      unfold bF
      rw [Finset.sup_insert, sup_comm (face _), sup_assoc]
    have hK : (MarkedY.Sp.{u} (k + 1) ⊔ bF.{u} W) ⊓ face (ivSet k p.1 p.2) =
        MarkedY.Sp.{u} (k + 1) ⊓ face (ivSet k p.1 p.2) := by
      refine le_antisymm ?_ (inf_le_inf_right _ le_sup_left)
      rintro U z ⟨hz | hz, hzV⟩
      · exact ⟨hz, hzV⟩
      · refine ⟨?_, hzV⟩
        obtain ⟨q, hq, hzq⟩ := (mem_bF z).1 hz
        have hqb : IsBead J q := (mem_beads J).1 (hW' hq)
        have hpq : p ≠ q := fun e => hp (e ▸ hq)
        obtain ⟨v, hv⟩ := vset_nonempty z
        exact mem_Sp_of_const z v fun w hw => bead_inter J
          ((mem_beads J).1 (hW (Finset.mem_insert_self _ _))) hqb hpq (hzV hw) (hzq hw)
          (hzV hv) (hzq hv)
    have hstep := attach_bead hp1 hp2 _ hK
    have hcomp := innerAnodyneExtensions.comp_mem _ _ (ih hW') hstep
    rw [Subcomplex.homOfLE_comp] at hcomp
    exact (homOfLE_congr innerAnodyneExtensions rfl e.symm _ _).1 hcomp

end Filt

/-! ### The spine of a necklace -/

/-- **The spine with all beads is the necklace.** -/
lemma spine_beads_eq (k : ℕ) (J : Finset (Fin (k + 2))) (h0 : (0 : Fin (k + 2)) ∈ J)
    (hN : Fin.last (k + 1) ∈ J) :
    MarkedY.Sp.{u} (k + 1) ⊔ bF.{u} (beads J) = NS.{u} ⟨k + 1, J, h0, hN⟩ := by
  classical
  ext U z
  constructor
  · rintro (hz | hz)
    · obtain ⟨i, hi⟩ := (mem_Sp z).1 hz
      intro c _ ⟨h1, h2⟩
      have a1 := hi (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      have a2 := hi (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last _)))
      simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ] at a1 a2
      rw [Fin.lt_def] at h1 h2
      omega
    · obtain ⟨p, hp, hzp⟩ := (mem_bF z).1 hz
      obtain ⟨-, -, -, -, hpn⟩ := (mem_beads J).1 hp
      intro c hc ⟨h1, h2⟩
      have a1 := (mem_ivSet _).1 (hzp (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
      have a2 := (mem_ivSet _).1 (hzp (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last _))))
      rw [Fin.lt_def] at h1 h2
      exact hpn c hc ⟨by omega, by omega⟩
  · intro hz
    change NOk (⟨k + 1, J, h0, hN⟩ : NShape) (objEquiv z) at hz
    set g := (objEquiv z).toOrderHom with hg
    have hmono : ∀ s, g 0 ≤ g s ∧ g s ≤ g (Fin.last _) := fun s =>
      ⟨g.monotone (Fin.zero_le _), g.monotone (Fin.le_last _)⟩
    by_cases hc : g 0 = g (Fin.last _)
    · refine Or.inl (mem_Sp_of_const z (g 0) fun w hw => ?_)
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hw
      exact le_antisymm (hc ▸ (hmono s).2) (hmono s).1
    · have hlt : (g 0).val < (g (Fin.last _)).val :=
        lt_of_le_of_ne (hmono (Fin.last _)).1 (fun e => hc (Fin.ext e))
      let L := J.filter fun c => c.val ≤ (g 0).val
      let R := J.filter fun c => (g (Fin.last _)).val ≤ c.val
      have hL : L.Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, Nat.zero_le _⟩⟩
      have hR : R.Nonempty := ⟨Fin.last _, Finset.mem_filter.2 ⟨hN, Nat.le_of_lt_succ (g _).isLt⟩⟩
      let a := L.max' hL
      let b := R.min' hR
      have ha : a ∈ L := L.max'_mem hL
      have hb : b ∈ R := R.min'_mem hR
      obtain ⟨haJ, ha0⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbJ, hb0⟩ := Finset.mem_filter.1 hb
      refine Or.inr ((mem_bF z).2 ⟨(a.val, b.val - a.val), (mem_beads J).2 ⟨by dsimp only; omega,
        by dsimp only; omega, ?_, ?_, ?_⟩, ?_⟩)
      · simpa using haJ
      · simpa [show a.val + (b.val - a.val) = b.val by omega] using hbJ
      · intro c hcJ ⟨h1, h2⟩
        by_cases hc0 : c.val ≤ (g 0).val
        · have := L.le_max' c (Finset.mem_filter.2 ⟨hcJ, hc0⟩)
          rw [Fin.le_def] at this
          omega
        · by_cases hc1 : (g (Fin.last _)).val ≤ c.val
          · have := R.min'_le c (Finset.mem_filter.2 ⟨hcJ, hc1⟩)
            rw [Fin.le_def] at this
            omega
          · exact hz c hcJ ⟨(show g 0 < c by rw [Fin.lt_def]; omega),
              (show c < g (Fin.last _) by rw [Fin.lt_def]; omega)⟩
      · intro v hv
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hv
        show g s ∈ ivSet k _ _
        rw [mem_ivSet]
        have := hmono s
        rw [Fin.le_def, Fin.le_def] at this
        dsimp only
        constructor <;> omega

/-- **The spine of a necklace is inner anodyne**: `Sp[N] ↪ NS S` (`N ≥ 1`). -/
theorem spine_neck_ia (k : ℕ) (J : Finset (Fin (k + 2))) (h0 : (0 : Fin (k + 2)) ∈ J)
    (hN : Fin.last (k + 1) ∈ J) (hle : MarkedY.Sp.{u} (k + 1) ≤ NS.{u} ⟨k + 1, J, h0, hN⟩) :
    innerAnodyneExtensions (Subcomplex.homOfLE hle) :=
  (homOfLE_congr innerAnodyneExtensions rfl (spine_beads_eq k J h0 hN) _ _).1
    (spine_beads_ia J (beads J) subset_rfl)

/-! ### Membership II for necklaces -/

/-- **Membership II at level one for the necklaces.** -/
theorem replMapR_neck : ReplMapRNeck.{u} := by
  rintro ⟨N, J, h0, hN⟩
  cases N with
  | zero =>
    -- the one-vertex necklace: `neck S ≅ Δ[0]`
    let S : NShape := ⟨0, J, h0, hN⟩
    have htop : NS.{u} S = ⊤ := by
      ext U z
      simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
      intro c _ ⟨h1, h2⟩
      have hc : c.val < 0 + 1 := c.isLt
      rw [Fin.lt_def] at h1
      omega
    let j : neck.{u} S ⟶ (Δ[0] : SSet.{u}) := toNS S ≫ (NS.{u} S).ι
    have : IsIso j := by
      have : IsIso (NS.{u} S).ι := by
        have : ∀ U, IsIso ((NS.{u} S).ι.app U) := fun U =>
          (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun z =>
            ⟨⟨z, by rw [htop]; trivial⟩, rfl⟩⟩
        exact NatIso.isIso_of_isIso_app _
      have : IsIso (toNS.{u} S) := ⟨⟨fromNS S, rfl, rfl⟩⟩
      infer_instance
    have h := wcontr_L_of_span (Y := neck.{u} S) (𝟙 _) j (innerAnodyneExtensions.of_isIso _)
      (innerAnodyneExtensions.of_isIso _) (nα S) (nω S) (by
        have e0 : j.app _ (nα S) = dv 0 0 := rfl
        have e1 : j.app _ (nω S) = dv 0 (Fin.last 0) := rfl
        rw [e0, e1]
        exact wcontr_mr_simplex 0)
    exact h
  | succ k =>
    let S : NShape := ⟨k + 1, J, h0, hN⟩
    have hle : MarkedY.Sp.{u} (k + 1) ≤ NS.{u} S := le_sup_left.trans (spine_beads_eq k J h0 hN).le
    let i : (MarkedY.Sp.{u} (k + 1) : SSet.{u}) ⟶ neck.{u} S := Subcomplex.homOfLE hle ≫ fromNS S
    have hi : innerAnodyneExtensions i :=
      innerAnodyneExtensions.comp_mem _ _ (spine_neck_ia k J h0 hN hle)
        (innerAnodyneExtensions.of_isIso _)
    let s₀ : (MarkedY.Sp.{u} (k + 1) : SSet.{u}) _⦋0⦌ := ⟨dv (k + 1) 0, CoreRes.vertex_mem_Sp' _ _⟩
    let s₁ : (MarkedY.Sp.{u} (k + 1) : SSet.{u}) _⦋0⦌ :=
      ⟨dv (k + 1) (Fin.last _), CoreRes.vertex_mem_Sp' _ _⟩
    have h := wcontr_L_of_span (Y := neck.{u} S) i (MarkedY.Sp.{u} (k + 1)).ι hi
      (SpineAnodyne.spine_innerAnodyne (k + 1)) s₀ s₁ (wcontr_mr_simplex (k + 1))
    exact h

/-- **Membership II holds.** -/
theorem replMapR_all : ReplMapR.{u} := replMapR_of_neck replMapR_neck

/-- **L3b from Membership I alone.** -/
theorem uE_t2_of_gadget (h1 : ReplGadget.{u}) (E : SSet.{u}) [E.Quasicategory] :
    StableAdams.SectionedFibrationClassification.CET.T2 (InnerHornRigidification.uE E) :=
  uE_t2_of_repl h1 replMapR_all E

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
