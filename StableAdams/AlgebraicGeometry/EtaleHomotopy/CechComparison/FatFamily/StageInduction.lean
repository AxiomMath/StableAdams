module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.StageMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degreewise construction of the thin replacement

Extending a stage family satisfying the invariants below `k` along the anodyne inclusion of the
stage subcomplex gives one satisfying them below `k + 1` (`natBelow_succ`, `kBelow_succ`,
`botBelow_succ`). Iterating from an arbitrary start gives a stage family satisfying the invariants
in all degrees (`stagesInf`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace FatReal

open Fat

variable {Y : SimplicialObject SSet.{u}} {L E : SSet.{u}} {K : L.Subcomplex}

lemma not_surjective_of_lt {j k : ℕ} (α : ⦋j⦌ ⟶ ⦋k⦌) (hj : j < k) :
    ¬ Function.Surjective α.toOrderHom := fun h => by
  have := Fintype.card_le_of_surjective _ h
  simp only [Fintype.card_fin] at this
  omega

lemma mcMap_mem_bd {j k : ℕ} (α : ⦋j⦌ ⟶ ⦋k⦌) (hj : j < k) {n : SimplexCategoryᵒᵖ}
    (c : (MC.{u} j).obj n) : (mcMap α).app n c ∈ (mcBd k).obj n := by
  have hα := not_surjective_of_lt α hj
  rcases c with ⟨⟨⟨x⟩, t⟩, ht⟩ | r
  · refine (mem_fatBd_iff (k := k) ⟨FS.post α x⟩).2 fun h => hα fun a => ?_
    obtain ⟨b, hb⟩ := h a
    exact ⟨_, hb⟩
  · change ¬ Function.Surjective (stdSimplex.objEquiv r ≫ α).toOrderHom
    intro h
    exact hα fun a => by obtain ⟨b, hb⟩ := h a; exact ⟨_, hb⟩

section Succ

variable {U : UFam Y L E} {f : FatFam Y L E} {gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E} {k : ℕ}
  (hN : NatBelow U k) (hK : KBelow K U gK k) (hB : BotBelow U f k) (hf : CompatAll f)
  (hfK : par K.ι f = thinFam Y gK)
  {Uk : Y.obj (op ⦋k⦌) ⊗ (MC.{u} k ⊗ L) ⟶ E}
  (hUk : (stageSub Y K k).ι ≫ Uk = stageMap hN hK hB hf hfK)

include hUk in
lemma Uk_apply {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) (c : (MC.{u} k).obj n)
    (l : L.obj n)
    (hw : ((y, (c, l)) : (Y.obj (op ⦋k⦌) ⊗ (MC.{u} k ⊗ L)).obj n) ∈ (stageSub Y K k).obj n) :
    Uk.app n (y, (c, l)) = stageApp K U f gK y c l := by
  let w : (stageSub Y K k : SSet.{u}).obj n := ⟨(y, (c, l)), hw⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hUk n) w

include hUk in
lemma Uk_in {j : ℕ} (hj : j < k) (α : ⦋j⦌ ⟶ ⦋k⦌) {n : SimplexCategoryᵒᵖ}
    (z : (Y.obj (op ⦋k⦌)).obj n) (c : (MC.{u} j).obj n) (l : L.obj n) :
    (U j).app n ((Y.map α.op).app n z, (c, l)) = Uk.app n (z, ((mcMap α).app n c, l)) := by
  rw [Uk_apply hN hK hB hf hfK hUk _ _ _ (mem_stage_B _ (mcMap_mem_bd α hj c) _),
    stageApp_B hN hK _ (mcMap_mem_bd α hj c), ← bd_indep hN hj α z c l]

include hUk in
lemma Uk_out {j : ℕ} (hj : j < k) (α : ⦋k⦌ ⟶ ⦋j⦌) {n : SimplexCategoryᵒᵖ}
    (z : (Y.obj (op ⦋j⦌)).obj n) (c : (MC.{u} k).obj n) (l : L.obj n) :
    Uk.app n ((Y.map α.op).app n z, (c, l)) = (U j).app n (z, ((mcMap α).app n c, l)) := by
  have hy : (Y.map α.op).app n z ∈ (latch Y k).obj n := ⟨j, hj, α, z, rfl⟩
  rw [Uk_apply hN hK hB hf hfK hUk _ _ _ (mem_stage_L hy _ _), stageApp_L hN hK hy,
    latchVal_eq hN hy hj α z rfl]

include hUk in
lemma Uk_endo (α : ⦋k⦌ ⟶ ⦋k⦌) {n : SimplexCategoryᵒᵖ} (z : (Y.obj (op ⦋k⦌)).obj n)
    (c : (MC.{u} k).obj n) (l : L.obj n) :
    Uk.app n ((Y.map α.op).app n z, (c, l)) = Uk.app n (z, ((mcMap α).app n c, l)) := by
  by_cases hα : α = 𝟙 _
  · subst hα
    rw [mcMap_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  · have hns : ¬ Function.Surjective α.toOrderHom := fun h =>
      hα (by have : Epi α := SimplexCategory.epi_iff_surjective.2 h; exact SimplexCategory.eq_id_of_epi α)
    have hb : (image α).len < k :=
      lt_of_boundary (factorThruImage α) (image.ι α) (by rw [image.fac]; exact hns)
    rw [show (Y.map α.op).app n z = (Y.map (factorThruImage α).op).app n
        ((Y.map (image.ι α).op).app n z) by rw [← Ymap_comp_apply, image.fac],
      Uk_out hN hK hB hf hfK hUk hb, Uk_in hN hK hB hf hfK hUk hb, mcMap_comp_apply, image.fac]

include hUk in
lemma natBelow_succ : NatBelow (Function.update U k Uk) (k + 1) := by
  intro j j' α hj hj'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · rw [Function.update_of_ne (ne_of_lt hj), Function.update_of_ne (ne_of_lt hj')]
    exact hN α hj hj'
  · rw [Function.update_of_ne (ne_of_lt hj), Function.update_self]
    ext n ⟨z, c, l⟩
    exact Uk_in hN hK hB hf hfK hUk hj α z c l
  · rw [Function.update_of_ne (ne_of_lt hj'), Function.update_self]
    ext n ⟨z, c, l⟩
    exact Uk_out hN hK hB hf hfK hUk hj' α z c l
  · rw [Function.update_self]
    ext n ⟨z, c, l⟩
    exact Uk_endo hN hK hB hf hfK hUk α z c l

include hUk in
lemma kBelow_succ : KBelow K (Function.update U k Uk) gK (k + 1) := by
  intro j hj n y c l hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [Function.update_of_ne (ne_of_lt hj)]
    exact hK j hj y c l hl
  · rw [Function.update_self, Uk_apply hN hK hB hf hfK hUk _ _ _ (mem_stage_K _ _ hl),
      stageApp_K _ _ hl]

include hUk in
lemma botBelow_succ : BotBelow (Function.update U k Uk) f (k + 1) := by
  intro j hj n y x t ht l
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [Function.update_of_ne (ne_of_lt hj)]
    exact hB j hj y x t ht l
  · rw [Function.update_self, Uk_apply hN hK hB hf hfK hUk _ _ _ (mem_stage_F _ (c := mcInl x t
      ht.not_isOne) ht _), stageApp_F hN hK hB hfK _ _ _ ht]

end Succ

/-! ### Iteration -/

section Iterate

variable (K) (f : FatFam Y L E) (gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E)

/-- A stage family satisfying the invariants below `k`. -/
structure Partial (k : ℕ) where
  /-- The family. -/
  U : UFam Y L E
  nat : NatBelow U k
  kb : KBelow K U gK k
  bot : BotBelow U f k

/-- The initial stage family. -/
def partialZero : Partial K f gK 0 where
  U j := (Y.obj (op ⦋j⦌) ◁ (cylR (fatπ j) ▷ L)) ≫ f j
  nat _ hj _ := absurd hj (Nat.not_lt_zero _)
  kb _ hj := absurd hj (Nat.not_lt_zero _)
  bot _ hj := absurd hj (Nat.not_lt_zero _)

variable {K f gK} (hf : CompatAll f) (hfK : par K.ι f = thinFam Y gK) [KanComplex E]

/-- **One extension step.** -/
def partialSucc {k : ℕ} (hT : anodyneExtensions (stageSub Y K k).ι) (P : Partial K f gK k) :
    Partial K f gK (k + 1) :=
  let h := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.exists_ext hT (stageMap P.nat P.kb P.bot hf hfK)
  { U := Function.update P.U k h.choose
    nat := natBelow_succ P.nat P.kb P.bot hf hfK h.choose_spec
    kb := kBelow_succ P.nat P.kb P.bot hf hfK h.choose_spec
    bot := botBelow_succ P.nat P.kb P.bot hf hfK h.choose_spec }

lemma partialSucc_U_of_lt {k : ℕ} (hT : anodyneExtensions (stageSub Y K k).ι)
    (P : Partial K f gK k) {j : ℕ} (hj : j < k) : (partialSucc hf hfK hT P).U j = P.U j :=
  Function.update_of_ne (ne_of_lt hj) _ _

variable (hT : ∀ k, anodyneExtensions (stageSub Y K k).ι)

/-- The sequence of stage families. -/
def partials (k : ℕ) : Partial K f gK k :=
  Nat.rec (motive := fun k => Partial K f gK k) (partialZero K f gK)
    (fun k P => partialSucc hf hfK (hT k) P) k

lemma partials_stable {k : ℕ} : ∀ {k' : ℕ}, k ≤ k' → ∀ j < k,
    (partials hf hfK hT k').U j = (partials hf hfK hT k).U j := by
  intro k' hk
  induction k', hk using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ k' hk ih =>
    intro j hj
    change (partialSucc hf hfK (hT k') (partials hf hfK hT k')).U j = _
    rw [partialSucc_U_of_lt hf hfK (hT k') _ (lt_of_lt_of_le hj hk), ih j hj]

/-- **The limiting stage family.** -/
def stagesInf : UFam Y L E := fun j => (partials hf hfK hT (j + 1)).U j

lemma stagesInf_eq {j k : ℕ} (hj : j < k) :
    stagesInf hf hfK hT j = (partials hf hfK hT k).U j :=
  (partials_stable hf hfK hT hj j (Nat.lt_succ_self j)).symm

lemma natBelow_stagesInf (k : ℕ) : NatBelow (stagesInf hf hfK hT) k := by
  intro j j' α _ _
  have hj : j < max j j' + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have hj' : j' < max j j' + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  rw [stagesInf_eq hf hfK hT hj, stagesInf_eq hf hfK hT hj']
  exact (partials hf hfK hT _).nat α hj hj'

lemma kBelow_stagesInf (k : ℕ) : KBelow K (stagesInf hf hfK hT) gK k := by
  intro j _ n y c l hl
  rw [stagesInf_eq hf hfK hT (Nat.lt_succ_self j)]
  exact (partials hf hfK hT _).kb j (Nat.lt_succ_self j) y c l hl

lemma botBelow_stagesInf (k : ℕ) : BotBelow (stagesInf hf hfK hT) f k := by
  intro j _ n y x t ht l
  rw [stagesInf_eq hf hfK hT (Nat.lt_succ_self j)]
  exact (partials hf hfK hT _).bot j (Nat.lt_succ_self j) y x t ht l

end Iterate

end FatReal

end StableAdams.EtaleHomotopyType
