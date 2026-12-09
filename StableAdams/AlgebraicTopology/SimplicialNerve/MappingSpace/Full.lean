module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.FullMixedCubeMaps
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller

@[expose] public section

/-!
# Coherent full mapping spaces are the prism right-Hom objects

The value of a simplex `f` of `Map_{N_hc C}(x, y)` at a flag pair `(B, T)` of `Wⁿ` is the top cube map
of the staircase `P_k`, `k = max B_q`, at the canonical cube point of `(B, T)`; by the invariance and
staircase-independence lemmas this is a simplicial map `Φ f : Wⁿ → K`. It is inverse to the
construction `Ψ` of coherent simplices from maps `Wⁿ → K`, so `Map_{N_hc C}(x, y) ≅ R_W K`, and the
right pinch corresponds to `ρ*`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentMapRes

universe v u

open SSet CubeNerve Binerve Pinched MappingSpace CoherentHorn

section PhiW

variable {n : ℕ}

/-- The staircase index `max B_q` of a flag pair. -/
noncomputable def kOf {q : ℕ} (w : WPU.{v} n q) : Fin (n + 1) := ((w.P.B (Fin.last q)).max' (w.P.nonempty _)).down

lemma kOf_piece {q : ℕ} (w : WPU.{v} n q) : InPiece (kOf w) w :=
  ⟨fun l hl => (Finset.le_max' _ _ hl : l ≤ _), fun l hl => w.le _ (Finset.max'_mem _ _) l hl⟩

lemma kOf_le {q : ℕ} (w : WPU.{v} n q) (k : Fin (n + 1)) (hk : InPiece k w) : kOf w ≤ k :=
  hk.1 _ (Finset.max'_mem _ _)

lemma piece_map (k : Fin (n + 1)) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (w : (WU.{v} n).obj U) (hw : InPiece k w) :
    InPiece k ((WU.{v} n).map θ w) :=
  ⟨fun l hl => hw.1 l (w.P.mono (Fin.le_last _) (Flag.restrict_subset _ _ _ hl)),
    fun l hl => hw.2 l (w.N.mono (Fin.le_last _) (Flag.restrict_subset _ _ _ hl))⟩

/-- **The flag pairs of the staircase `P_k` lie in the piece `k`.** -/
lemma Mz_piece (k : Fin (n + 1)) {U : SimplexCategoryᵒᵖ} (a b : T.{v} (n + 1)) (ha : (zk k a.as.down).2 = 0)
    (hb : (zk k b.as.down).2 = 1) (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    InPiece k ((Mz (zk k) a b ha hb).app U X) := by
  have hbot : ∀ s : Fin (n + 2), (zk k s).2 = 0 → (zk k s).1 ≤ k := fun s hs => by
    by_cases h : s.val ≤ k.val
    · change ((zk k s).1).val ≤ k.val; rw [zk_fst_of_le k s h]; exact h
    · rw [zk_snd_of_lt k s (by omega)] at hs; exact absurd hs (by decide)
  have htop : ∀ s : Fin (n + 2), (zk k s).2 = 1 → k ≤ (zk k s).1 := fun s hs => by
    by_cases h : s.val ≤ k.val
    · rw [zk_snd_of_le k s h] at hs; exact absurd hs (by decide)
    · change k.val ≤ ((zk k s).1).val; rw [zk_fst_of_lt k s (by omega)]; omega
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨hl, -⟩ := (mem_fflag (hS := botS_mono X) (hne := botS_ne X 0)).1 hl
    rcases mem_botS.1 hl with rfl | ⟨s, hs, -, rfl⟩
    · exact hbot _ ha
    · exact hbot _ hs
  · obtain ⟨hl, -⟩ := (mem_fflag (hS := topS_mono X) (hne := topS_ne X 0)).1 hl
    rcases mem_topS.1 hl with rfl | ⟨s, hs, -, rfl⟩
    · exact htop _ hb
    · exact htop _ hs

lemma chainOf_wk.{r} (k : Fin (n + 1)) : chainOf (wk.{r} k) = zk k := rfl

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} (f : (FMap x y).obj (op ⦋n⦌))

lemma Tab_canon' {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (z : Fin (q + 1) →o Fin (n + 1) × Fin 2)
    (hzw : chainOf w = z) (hz : StrictMono z) (a b : T.{v} q) (h : a.as ≤ b.as) (ha : (chainOf w a.as.down).2 = 0)
    (hb : (chainOf w b.as.down).2 = 1) (ha' : (z a.as.down).2 = 0) (hb' : (z b.as.down).2 = 1)
    {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    (Tab f w a b h ha hb).app U X = (Tab f w a b h ha hb).app U (canon z a b ((Mz z a b ha' hb').app U X)) := by
  subst hzw
  exact Tab_canon f w hz a b h ha hb X

/-- The value of `Φ f` at a flag pair. -/
@[irreducible] noncomputable def phiF {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len) : (KH x y).obj U :=
  (TopK f (kOf w)).app U (canon (zk (kOf w)) ⟨p0⟩ ⟨pL⟩ w)

lemma phiF_eq {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len) :
    phiF f w = (TopK f (kOf w)).app U (canon (zk (kOf w)) ⟨p0⟩ ⟨pL⟩ w) := by
  unfold phiF; rfl

lemma phiF_piece {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len) (k : Fin (n + 1)) (hk : InPiece k w) :
    phiF f w = (TopK f k).app U (canon (zk k) ⟨p0⟩ ⟨pL⟩ w) :=
  (phiF_eq f w).trans (TopK_indep f w (kOf w) k (kOf_le w k hk) (kOf_piece w) hk)

/-- **Restriction of canonical points**: up to the cube map, the canonical point of a restriction is
the restriction of the canonical point. -/
lemma TopK_canon_map (k : Fin (n + 1)) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (w : (WU.{v} n).obj U)
    (hw : InPiece k w) :
    (TopK f k).app V (canon (zk k) ⟨p0⟩ ⟨pL⟩ ((WU.{v} n).map θ w)) =
      (TopK f k).app V ((Cube (CubeNerve.Int (p0.{v} (n := n)) pL)).map θ (canon (zk k) ⟨p0⟩ ⟨pL⟩ w)) := by
  have hinv := Tab_canon' f (wk.{max u v} k) (zk k) (chainOf_wk.{max u v} k) (zk_strictMono k) ⟨p0⟩ ⟨pL⟩ p0_le_pL'
    (zk_zero k) (zk_last k) (zk_zero k) (zk_last k)
    ((Cube (CubeNerve.Int (p0.{v} (n := n)) pL)).map θ (canon (zk k) ⟨p0⟩ ⟨pL⟩ w))
  have hM : (Mz (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ (zk_zero k) (zk_last k)).app V
      ((Cube (CubeNerve.Int (p0.{v} (n := n)) pL)).map θ (canon (zk k) ⟨p0⟩ ⟨pL⟩ w)) = (WU.{v} n).map θ w := by
    rw [NatTrans.naturality_apply (Mz (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ (zk_zero k) (zk_last k)) θ, Mz_canon k w hw]
  exact (hinv.trans (congrArg (fun m => (TopK f k).app V (canon (zk k) ⟨p0⟩ ⟨pL⟩ m)) hM)).symm

lemma phiF_natural {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (w : (WU.{v} n).obj U) :
    phiF f ((WU.{v} n).map θ w) = (KH x y).map θ (phiF f w) := by
  have e1 := phiF_piece f ((WU.{v} n).map θ w) (kOf w) (piece_map _ θ w (kOf_piece w))
  have e2 := TopK_canon_map f (kOf w) θ w (kOf_piece w)
  have e3 := NatTrans.naturality_apply (TopK f (kOf w)) θ (canon (zk (kOf w)) ⟨p0⟩ ⟨pL⟩ w)
  exact (e1.trans e2).trans (e3.trans (congrArg _ (phiF_eq f w).symm))

/-- **`Φ f : Wⁿ → K`.** -/
noncomputable def PhiW : WU.{v} n ⟶ KH x y where
  app U := ↾fun w => phiF f w
  naturality U V θ := by
    ext w
    exact phiF_natural f θ w

lemma PhiW_app {U : SimplexCategoryᵒᵖ} (w : (WU.{v} n).obj U) : (PhiW f).app U w = phiF f w := rfl

/-- **The top cube map of `P_k` is the flag pair followed by `Φ f`.** -/
lemma Mz_PhiW (k : Fin (n + 1)) :
    Mz (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ (zk_zero k) (zk_last k) ≫ PhiW f = TopK f k := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => ?_)
  have e1 := phiF_piece f ((Mz (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ (zk_zero k) (zk_last k)).app U X) k
    (Mz_piece k _ _ (zk_zero k) (zk_last k) X)
  have e2 := Tab_canon' f (wk.{max u v} k) (zk k) (chainOf_wk.{max u v} k) (zk_strictMono k) ⟨p0⟩ ⟨pL⟩ p0_le_pL'
    (zk_zero k) (zk_last k) (zk_zero k) (zk_last k) X
  refine (PhiW_app f ((Mz (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ (zk_zero k) (zk_last k)).app U X)).trans ?_
  exact e1.trans e2.symm

end PhiW

/-! ### Padding mixed intervals -/

section Pads

variable {J : Type v} [LinearOrder J]

/-- **Left padding** `(Δ[1])^{(a, b)} → (Δ[1])^{(a₀, b)}`: zero below `a`, one at `a`. -/
def padA (a₀ a b : J) : Cube (CubeNerve.Int a b) ⟶ Cube (CubeNerve.Int a₀ b) where
  app U := ↾fun X => mkC fun w => if h : a < w.1 then cv X ⟨w.1, h, w.2.2⟩ else if w.1 = a then CubeNerve.cst 1 U
    else CubeNerve.cst 0 U
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun X => funext fun w => by
    change (if h : a < w.1 then _ else if w.1 = a then CubeNerve.cst 1 V else CubeNerve.cst 0 V) =
      (Δ[1] : SSet.{v}).map θ (if h : a < w.1 then _ else if w.1 = a then CubeNerve.cst 1 U else CubeNerve.cst 0 U)
    split_ifs <;> rfl

/-- **Right padding** `(Δ[1])^{(a, b)} → (Δ[1])^{(a, b₀)}`: one at `b`, zero above `b`. -/
def padB (a b b₀ : J) : Cube (CubeNerve.Int a b) ⟶ Cube (CubeNerve.Int a b₀) where
  app U := ↾fun X => mkC fun w => if h : w.1 < b then cv X ⟨w.1, w.2.1, h⟩ else if w.1 = b then CubeNerve.cst 1 U
    else CubeNerve.cst 0 U
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun X => funext fun w => by
    change (if h : w.1 < b then _ else if w.1 = b then CubeNerve.cst 1 V else CubeNerve.cst 0 V) =
      (Δ[1] : SSet.{v}).map θ (if h : w.1 < b then _ else if w.1 = b then CubeNerve.cst 1 U else CubeNerve.cst 0 U)
    split_ifs <;> rfl

lemma padA_val (a₀ a b : J) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a b)).obj U) (w : CubeNerve.Int a₀ b) :
    cv ((padA a₀ a b).app U X) w = if h : a < w.1 then cv X ⟨w.1, h, w.2.2⟩ else if w.1 = a then CubeNerve.cst 1 U
      else CubeNerve.cst 0 U := rfl

lemma padB_val (a b b₀ : J) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a b)).obj U) (w : CubeNerve.Int a b₀) :
    cv ((padB a b b₀).app U X) w = if h : w.1 < b then cv X ⟨w.1, w.2.1, h⟩ else if w.1 = b then CubeNerve.cst 1 U
      else CubeNerve.cst 0 U := rfl

end Pads

section PadTab

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}
  (f : (FMap x y).obj (op ⦋n⦌))

lemma Tab_padA {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a₀ a b : T.{v} q) (h₀ : a₀.as ≤ a.as)
    (h : a.as < b.as) (ha₀ : (chainOf w a₀.as.down).2 = 0) (ha : (chainOf w a.as.down).2 = 0)
    (hb : (chainOf w b.as.down).2 = 1) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    (Tab f w a₀ b (h₀.trans h.le) ha₀ hb).app U ((padA a₀.as a.as b.as).app U X) = (Tab f w a b h.le ha hb).app U X := by
  rcases h₀.lt_or_eq with h₀ | h₀
  · rw [Tab_split_bot f w a₀ a b h₀ h ha₀ hb ha _ (by
      rw [padA_val, dite_eq_right (lt_irrefl _), ite_eq_left rfl])]
    congr 1
    funext s
    change (if h' : a.as < s.1 then _ else _) = cv X s
    rw [dite_eq_left s.2.1]
  · obtain rfl : a₀ = a := by cases a₀; cases a; cases h₀; rfl
    congr 1
    funext s
    change (if h' : a₀.as < s.1 then _ else _) = cv X s
    rw [dite_eq_left s.2.1]

lemma Tab_padB {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a b b₀ : T.{v} q) (h₀ : b.as ≤ b₀.as)
    (h : a.as < b.as) (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1)
    (hb₀ : (chainOf w b₀.as.down).2 = 1) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    (Tab f w a b₀ (h.le.trans h₀) ha hb₀).app U ((padB a.as b.as b₀.as).app U X) = (Tab f w a b h.le ha hb).app U X := by
  rcases h₀.lt_or_eq with h₀ | h₀
  · rw [Tab_split_top f w a b b₀ h h₀ ha hb₀ hb _ (by
      rw [padB_val, dite_eq_right (lt_irrefl _), ite_eq_left rfl])]
    congr 1
    funext s
    change (if h' : s.1 < b.as then _ else _) = cv X s
    rw [dite_eq_left s.2.2]
  · obtain rfl : b₀ = b := by cases b₀; cases b; cases h₀; rfl
    congr 1
    funext s
    change (if h' : s.1 < b₀.as then _ else _) = cv X s
    rw [dite_eq_left s.2.2]

end PadTab

section PadFlags

variable {n q : ℕ} (z : Fin (q + 1) →o Fin (n + 1) × Fin 2)

lemma ival_cst_zero {U : SimplexCategoryᵒᵖ} (t : Fin (U.unop.len + 1)) : ¬ ival (CubeNerve.cst.{v} 0 U) t = 1 :=
  fun e => absurd (show (0 : Fin 2) = 1 from e) (by decide)

lemma ival_cst_one {U : SimplexCategoryᵒᵖ} (t : Fin (U.unop.len + 1)) : ival (CubeNerve.cst.{v} 1 U) t = 1 := rfl

/-- **Left padding does not change the flag pair.** -/
lemma Mz_padA (a₀ a b : T.{v} q) (h₀ : a₀.as ≤ a.as) (h : a.as < b.as) (ha₀ : (z a₀.as.down).2 = 0)
    (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1) :
    padA a₀.as a.as b.as ≫ Mz (n := n) z a₀ b ha₀ hb = Mz z a b ha hb := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => ?_)
  have hY := fun s => padA_val a₀.as a.as b.as X s
  apply WPU.ext'
  · change fflag (botS z a₀ b ((padA a₀.as a.as b.as).app U X)) (botS_mono _) (botS_ne _ 0) =
      fflag (botS z a b X) (botS_mono X) (botS_ne X 0)
    refine (fflag_eq_of_sub _ _ _ _ _ _ (fun t l hl => ?_) (ULift.up (z a.as.down).1) (mem_botS.2 (Or.inl rfl))
      (fun t l hl hn => ?_)).symm
    · rcases mem_botS.1 hl with rfl | ⟨s, hs, h1, rfl⟩
      · rcases h₀.lt_or_eq with h₀' | h₀'
        · refine mem_botS.2 (Or.inr ⟨⟨a.as, h₀', h⟩, ha, ?_, rfl⟩)
          rw [hY, dite_eq_right (lt_irrefl _), ite_eq_left rfl]; rfl
        · exact mem_botS.2 (Or.inl (by rw [h₀']))
      · refine mem_botS.2 (Or.inr ⟨⟨s.1, h₀.trans_lt s.2.1, s.2.2⟩, hs, ?_, rfl⟩)
        rw [hY, dite_eq_left s.2.1]; exact h1
    · rcases mem_botS.1 hl with rfl | ⟨s, hs, h1, rfl⟩
      · exact (z.monotone (show a₀.as.down ≤ a.as.down from h₀)).1
      · rw [hY] at h1
        split_ifs at h1 with h2 h3
        · exact absurd (mem_botS.2 (Or.inr ⟨⟨s.1, h2, s.2.2⟩, hs, h1, rfl⟩)) hn
        · change ULift.up.{v} (z s.1.down).1 ≤ ULift.up.{v} (z a.as.down).1; rw [h3]
        · exact absurd h1 (ival_cst_zero t)
  · change fflag (topS z a₀ b ((padA a₀.as a.as b.as).app U X)) (topS_mono _) (topS_ne _ 0) =
      fflag (topS z a b X) (topS_mono X) (topS_ne X 0)
    refine fflag_congr (funext fun t => Finset.ext fun l => ?_) _ _ _ _
    rw [mem_topS, mem_topS]
    constructor
    · rintro (h1 | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl h1
      · rw [hY] at h1
        split_ifs at h1 with h2 h3
        · exact Or.inr ⟨⟨s.1, h2, s.2.2⟩, hs, h1, rfl⟩
        · exfalso
          have : (z s.1.down).2 = (z a.as.down).2 := by change (z s.1.down).2 = _; rw [h3]
          rw [hs, ha] at this; exact absurd this (by decide)
        · exact absurd h1 (ival_cst_zero t)
    · rintro (h1 | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨⟨s.1, h₀.trans_lt s.2.1, s.2.2⟩, hs, ?_, rfl⟩
        rw [hY, dite_eq_left s.2.1]; exact h1

/-- **Right padding does not change the flag pair.** -/
lemma Mz_padB (a b b₀ : T.{v} q) (h₀ : b.as ≤ b₀.as) (h : a.as < b.as) (ha : (z a.as.down).2 = 0)
    (hb : (z b.as.down).2 = 1) (hb₀ : (z b₀.as.down).2 = 1) :
    padB a.as b.as b₀.as ≫ Mz (n := n) z a b₀ ha hb₀ = Mz z a b ha hb := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => ?_)
  have hY := fun s => padB_val a.as b.as b₀.as X s
  apply WPU.ext'
  · change fflag (botS z a b₀ ((padB a.as b.as b₀.as).app U X)) (botS_mono _) (botS_ne _ 0) =
      fflag (botS z a b X) (botS_mono X) (botS_ne X 0)
    refine fflag_congr (funext fun t => Finset.ext fun l => ?_) _ _ _ _
    rw [mem_botS, mem_botS]
    constructor
    · rintro (h1 | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl h1
      · rw [hY] at h1
        split_ifs at h1 with h2 h3
        · exact Or.inr ⟨⟨s.1, s.2.1, h2⟩, hs, h1, rfl⟩
        · exfalso
          have : (z s.1.down).2 = (z b.as.down).2 := by change (z s.1.down).2 = _; rw [h3]
          rw [hs, hb] at this; exact absurd this (by decide)
        · exact absurd h1 (ival_cst_zero t)
    · rintro (h1 | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨⟨s.1, s.2.1, s.2.2.trans_le h₀⟩, hs, ?_, rfl⟩
        rw [hY, dite_eq_left s.2.2]; exact h1
  · change fflag (topS z a b₀ ((padB a.as b.as b₀.as).app U X)) (topS_mono _) (topS_ne _ 0) =
      fflag (topS z a b X) (topS_mono X) (topS_ne X 0)
    refine (fflag_eq_of_sub _ _ _ _ _ _ (fun t l hl => ?_) (OrderDual.toDual (ULift.up.{v} (z b.as.down).1))
      (mem_topS.2 (Or.inl rfl)) (fun t l hl hn => ?_)).symm
    · rcases mem_topS.1 hl with rfl | ⟨s, hs, h1, rfl⟩
      · rcases h₀.lt_or_eq with h₀' | h₀'
        · refine mem_topS.2 (Or.inr ⟨⟨b.as, h, h₀'⟩, hb, ?_, rfl⟩)
          rw [hY, dite_eq_right (lt_irrefl _), ite_eq_left rfl]; rfl
        · exact mem_topS.2 (Or.inl (by rw [h₀']))
      · refine mem_topS.2 (Or.inr ⟨⟨s.1, s.2.1, s.2.2.trans_le h₀⟩, hs, ?_, rfl⟩)
        rw [hY, dite_eq_left s.2.2]; exact h1
    · rcases mem_topS.1 hl with rfl | ⟨s, hs, h1, rfl⟩
      · exact OrderDual.toDual_le_toDual.2 (z.monotone (show b.as.down ≤ b₀.as.down from h₀)).1
      · rw [hY] at h1
        split_ifs at h1 with h2 h3
        · exact absurd (mem_topS.2 (Or.inr ⟨⟨s.1, s.2.1, h2⟩, hs, h1, rfl⟩)) hn
        · change OrderDual.toDual (ULift.up.{v} (z s.1.down).1) ≤ OrderDual.toDual (ULift.up.{v} (z b.as.down).1)
          rw [h3]
        · exact absurd h1 (ival_cst_zero t)

end PadFlags

/-! ### The inverse laws -/

section Inverse

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}
  (f : (FMap x y).obj (op ⦋n⦌))

/-- **Every mixed cube map of a staircase is its flag pair followed by `Φ f`.** -/
lemma Tab_staircase (k : Fin (n + 1)) (a b : T.{v} (n + 1)) (h : a.as ≤ b.as) (ha : (zk k a.as.down).2 = 0)
    (hb : (zk k b.as.down).2 = 1) : Tab f (wk.{max u v} k) a b h ha hb = Mz (zk k) a b ha hb ≫ PhiW f := by
  have hab : a.as < b.as := lt_of_le_of_ne h (fun e => by
    have : (zk k a.as.down).2 = (zk k b.as.down).2 := by rw [e]
    rw [ha, hb] at this; exact absurd this (by decide))
  have h0a : (⟨p0.{v}⟩ : T.{v} (n + 1)).as ≤ a.as := Fin.zero_le _
  have hbL : b.as ≤ (⟨pL.{v}⟩ : T.{v} (n + 1)).as := Fin.le_last _
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => ?_)
  have e1 := Tab_padA f (wk.{max u v} k) ⟨p0⟩ a b h0a hab (zk_zero k) ha hb X
  have e2 := Tab_padB f (wk.{max u v} k) ⟨p0⟩ b ⟨pL⟩ hbL (h0a.trans_lt hab) (zk_zero k) hb (zk_last k)
    ((padA (p0.{v} (n := n)) a.as b.as).app U X)
  have e3 := congrArg (fun F => F.app U ((padB (p0.{v} (n := n)) b.as pL).app U ((padA (p0.{v} (n := n)) a.as b.as).app U X)))
    (Mz_PhiW f k)
  have e4 := congrArg (fun F => F.app U X) (Mz_padA (n := n) (zk k) ⟨p0⟩ a b h0a hab (zk_zero k) ha hb)
  have e5 := congrArg (fun F => F.app U ((padA (p0.{v} (n := n)) a.as b.as).app U X))
    (Mz_padB (n := n) (zk k) ⟨p0⟩ b ⟨pL⟩ hbL (h0a.trans_lt hab) (zk_zero k) hb (zk_last k))
  simp only [NatTrans.comp_app] at e3 e4 e5
  refine e1.symm.trans (e2.symm.trans (e3.symm.trans ?_))
  exact congrArg (fun m => (PhiW f).app U m) (e5.trans e4)

/-- **A simplex of `f` is determined by its mixed cube maps.** -/
lemma f_eq_Psiz {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (z : Fin (q + 1) →o Fin (n + 1) × Fin 2)
    (hzw : chainOf w = z) (g : WU.{v} n ⟶ KH x y)
    (hD : ∀ (a b : T.{v} q) (h : a.as ≤ b.as) (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1)
      (ha' : (z a.as.down).2 = 0) (hb' : (z b.as.down).2 = 1), Tab f w a b h ha hb = Mz z a b ha' hb' ≫ g) :
    f.1.app _ w = Psiz x y z g := by
  subst hzw
  refine eq_of_toData (obz x y (chainOf w)) (f_obj f w) (fun _ => rfl) fun a b h => ?_
  refine ((toData_tr (f.1.app _ w) _ (f_obj f w) a b h).symm).trans ?_
  refine Eq.trans ?_ (comp_eqToHom_self _ _).symm
  refine Eq.trans ?_ (toData_ofData_f (Dz x y (chainOf w) g) a b h).symm
  by_cases hm : (chainOf w a.as.down).2 = 0 ∧ (chainOf w b.as.down).2 = 1
  · rw [Dz_f_mix _ a b h hm]
    have := eq_comp_eqToHom_of ((toData _ O (TF f w)).f a b h) _ _ (hD a b h hm.1 hm.2 hm.1 hm.2)
    exact this.trans (Category.assoc _ _ _)
  · rw [Dz_f_id _ a b h hm]
    exact TF_id f w a b h hm

/-- **The staircase simplices of `f` are those of `Φ f`.** -/
lemma f_wk (k : Fin (n + 1)) : f.1.app _ (wk.{max u v} k) = Psiz x y (zk k) (PhiW f) :=
  f_eq_Psiz f (wk.{max u v} k) (zk k) (chainOf_wk.{max u v} k) (PhiW f)
    fun a b h _ _ ha' hb' => Tab_staircase f k a b h ha' hb'

/-- **`Ψ ∘ Φ = id`.** -/
theorem PsiF_PhiW : PsiF (PhiW f) = f := by
  apply Subtype.ext
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨q⟩⟩ := U
  change Psiz x y (chainOf w) (PhiW f) = f.1.app _ w
  obtain ⟨k, hk⟩ := Staircase.exists_Vert w
  obtain ⟨u, rfl⟩ := (Staircase.mem_range_Pmap.{max u v} k w).2 hk
  set θ := stdSimplex.objEquiv u
  have hP : (Staircase.Pmap.{max u v} k).app _ u = ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map θ.op (wk.{max u v} k) := rfl
  have hch : chainOf (((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map θ.op (wk.{max u v} k)) = (zk k).comp θ.toOrderHom := by
    rw [← chainOf_wk.{max u v} k]; rfl
  rw [hP, hch, Psiz_comp θ (PhiW f), ← f_wk f k]
  exact (NatTrans.naturality_apply f.1 θ.op (wk.{max u v} k)).symm

lemma Mz_congr {q : ℕ} {z z' : Fin (q + 1) →o Fin (n + 1) × Fin 2} (hz : z = z') (a b : T.{v} q)
    (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1) (ha' : (z' a.as.down).2 = 0) (hb' : (z' b.as.down).2 = 1) :
    Mz.{v} z a b ha hb = Mz z' a b ha' hb' := by
  subst hz; rfl

lemma comp2_eqToHom3' {C : Type*} [Category C] {A B C' D E : C} (f' : A ⟶ B) (g : B ⟶ C') (p : C' = D) (q : D = E)
    (r : E = C') : ((f' ≫ g ≫ eqToHom p) ≫ eqToHom q) ≫ eqToHom r = f' ≫ g := by
  subst p q; simp

omit f in
/-- **The top cube map of a staircase of `Ψ g` is the flag pair followed by `g`.** -/
lemma TopK_PsiF (g : WU.{v} n ⟶ KH x y) (k : Fin (n + 1)) :
    TopK (PsiF g) k = Mz (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ (zk_zero k) (zk_last k) ≫ g := by
  have h1 := toData_tr ((PsiF g).1.app _ (wk.{max u v} k)) _ (f_obj (PsiF g) (wk.{max u v} k)) ⟨p0⟩ ⟨pL⟩ p0_le_pL'
  have h2 : (toData _ O ((PsiF g).1.app _ (wk.{max u v} k))).f ⟨p0⟩ ⟨pL⟩ p0_le_pL' =
      (Dz x y (chainOf (wk.{max u v} k)) g).f ⟨p0⟩ ⟨pL⟩ p0_le_pL' :=
    toData_ofData_f (Dz x y (chainOf (wk.{max u v} k)) g) ⟨p0⟩ ⟨pL⟩ p0_le_pL'
  rw [Dz_f_mix (z := chainOf (wk.{max u v} k)) g ⟨p0⟩ ⟨pL⟩ p0_le_pL' ⟨zk_zero k, zk_last k⟩] at h2
  unfold TopK Tab
  change (toData _ O (tr _ _ _)).f _ _ _ ≫ _ = _
  rw [h1, h2, Mz_congr (chainOf_wk.{max u v} k) ⟨p0⟩ ⟨pL⟩ (zk_zero k) (zk_last k) (zk_zero k) (zk_last k)]
  exact comp2_eqToHom3' _ _ _ _ _

omit f in
/-- **`Φ ∘ Ψ = id`.** -/
theorem PhiW_PsiF (g : WU.{v} n ⟶ KH x y) : PhiW (PsiF g) = g := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  refine (PhiW_app (PsiF g) w).trans ((phiF_eq (PsiF g) w).trans ?_)
  rw [TopK_PsiF g (kOf w)]
  change g.app U ((Mz (zk (kOf w)) ⟨p0.{v}⟩ ⟨pL.{v}⟩ (zk_zero _) (zk_last _)).app U (canon (zk (kOf w)) ⟨p0⟩ ⟨pL⟩ w)) = _
  rw [Mz_canon (kOf w) w (kOf_piece w)]

end Inverse

/-! ### The identification -/

section Iso

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌}

/-- **The degreewise identification** `Map_{N_hc C}(x, y)_n ≃ Hom(Wⁿ, C(x, y))`. -/
noncomputable def fullMapEquiv (U : SimplexCategoryᵒᵖ) : (FMap x y).obj U ≃ (RW.{v, u} (KH x y)).obj U where
  toFun f := ULift.up (PhiW (n := U.unop.len) f)
  invFun g := PsiF g.down
  left_inv f := PsiF_PhiW (n := U.unop.len) f
  right_inv g := ULift.ext (PhiW_PsiF g.down)

lemma PhiW_natural {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (f : (FMap x y).obj (op ⦋n⦌)) :
    PhiW ((FMap x y).map α.op f) = WMapU α ≫ PhiW f := by
  conv_lhs => rw [← PsiF_PhiW f, PsiF_natural α (PhiW f)]
  exact PhiW_PsiF _

/-- **`Map_{N_hc C}(x, y) ≅ R_W C(x, y)`** as simplicial sets. -/
noncomputable def fullMapIso : FMap x y ≅ RW.{v, u} (KH x y) :=
  NatIso.ofComponents (fun U => (fullMapEquiv U).toIso) (fun {U V} θ => by
    ext f
    exact ULift.ext (PhiW_natural θ.unop f))

lemma fullMapIso_hom_app {U : SimplexCategoryᵒᵖ} (f : (FMap x y).obj U) :
    ((fullMapIso (x := x) (y := y)).hom.app U f).down = PhiW (n := U.unop.len) f := rfl

end Iso

end CoherentMapRes

end StableAdams.SectionedFibrationClassification
