module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.OneDegreeExtension
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.EquivariantLatchingMatching
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Equivariant.Lifting
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.TrivialClass
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# BF lifting by induction on the rank

Record `bf-gamma-degreewise-lifting-and-factorization`, lifting half, with the record's proof:
given a lifting square, assume the filler is defined below rank `n`. The incoming and outgoing
compatibility equations give a pointed `Σₙ` lifting square with left arrow `λ_n(i)` and right
arrow `μ_n(p)` (`topMap`, `botMap`, `square`); its top map uses the given square on `A(n₊)` and
the lower filler on `L_n B`, its bottom map the given square on `B(n₊)` and the lower filler on
`M_n`. A lift in that square is the rank-`n` component, and the one-degree extension theorem
(`extRes` is full and faithful) extends the lower natural transformation by it. Starting from the
empty truncation and inducting through ℕ (every map of `𝓕` lives in a finite truncation) gives a
natural filler.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open OneDeg

/-! ### The extension data of a restricted diagram -/

lemma extRes_res_a (n : ℕ) (A : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) :
    ((extRes.{u} n).obj ((resLT (n + 1)).obj A)).a.hom = (latchMap n A).hom := by
  apply tLatch_hom_ext (D := ((extRes.{u} n).obj ((resLT (n + 1)).obj A)).D)
  intro i
  rw [extRes_a_leg]
  change A.map i.hom = latchι n A i ≫ (latchMap n A).hom
  exact (latchι_latchMap n A i).symm

lemma extRes_res_b (n : ℕ) (A : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) :
    ((extRes.{u} n).obj ((resLT (n + 1)).obj A)).b.hom = (matchMap n A).hom := by
  apply tMatch_hom_ext (D := ((extRes.{u} n).obj ((resLT (n + 1)).obj A)).D)
  intro p
  rw [extRes_b_leg]
  change A.map p.hom = (matchMap n A).hom ≫ matchπ n A p
  exact (matchMap_matchπ n A p).symm

section Square

variable {A B X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) (t : A ⟶ X) (b : B ⟶ Y)

/-- A filler on ranks `< k`. -/
structure PLift (k : ℕ) where
  /-- the partial filler -/
  φ : (resLT k).obj B ⟶ (resLT k).obj X
  htop : (resLT k).map i ≫ φ = (resLT k).map t
  hbot : φ ≫ (resLT k).map p = (resLT k).map b

/-- The empty filler on the empty truncation. -/
def plift0 : PLift i p t b 0 where
  φ := { app := fun Z => absurd Z.property (Nat.not_lt_zero _)
         naturality := fun Z => absurd Z.property (Nat.not_lt_zero _) }
  htop := NatTrans.ext (funext fun Z => absurd Z.property (Nat.not_lt_zero _))
  hbot := NatTrans.ext (funext fun Z => absurd Z.property (Nat.not_lt_zero _))

variable {i p t b} (sq : t ≫ p = i ≫ b)

section Step

variable {n : ℕ} (L : PLift i p t b n)

lemma topMap_w : (latchMap n A).hom ≫ t.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) =
    (latchFunctor n A i).hom ≫ ((skLT n).map L.φ).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) ≫ (latchMap n X).hom := by
  have h1 : (latchFunctor n A i).hom ≫ ((skLT n).map L.φ).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) =
      (latchFunctor n A t).hom := by
    change ((skLT n).map ((resLT n).map i)).app _ ≫ ((skLT n).map L.φ).app _ =
      ((skLT n).map ((resLT n).map t)).app _
    rw [← NatTrans.comp_app, ← Functor.map_comp, L.htop]
  rw [← Category.assoc, h1]
  exact (congrArg Action.Hom.hom (latchMap_naturality n t)).symm

/-- The top map of the rank-`n` square: `A(n₊) ⨿_{L_n A} L_n B → X(n₊)`. -/
noncomputable def topMap : relLatchAct n i ⟶ actOf X n where
  hom := pushout.desc (t.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) (((skLT n).map L.φ).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) ≫
    (latchMap n X).hom) (topMap_w L)
  comm σ := by
    apply pushout.hom_ext
    · change pushout.inl _ _ ≫ relLatchSrcρ n i σ ≫ _ = pushout.inl _ _ ≫ _ ≫ X.map σ.asIso.hom
      simp only [relLatchSrcρ, pushout.inl_desc_assoc, pushout.inl_desc_assoc, Category.assoc,
        pushout.inl_desc]
      exact t.naturality σ.asIso.hom
    · change pushout.inr _ _ ≫ relLatchSrcρ n i σ ≫ _ = pushout.inr _ _ ≫ _ ≫ X.map σ.asIso.hom
      simp only [relLatchSrcρ, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
      have e1 := (actMap ((skLT n).map L.φ) n).comm σ
      have e2 := (latchMap n X).comm σ
      change ((latchAct n B).ρ σ).asHom ≫ ((skLT n).map L.φ).app _ = _ at e1
      rw [← Category.assoc, e1, Category.assoc]
      exact congrArg (_ ≫ ·) e2

lemma botMap_w : b.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) ≫ (matchMap n Y).hom =
    ((matchMap n B).hom ≫ ((cskLT n).map L.φ).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) ≫ (matchFunctor n X p).hom := by
  have h1 : ((cskLT n).map L.φ).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) ≫ (matchFunctor n X p).hom =
      (matchFunctor n B b).hom := by
    change ((cskLT n).map L.φ).app _ ≫ ((cskLT n).map ((resLT n).map p)).app _ =
      ((cskLT n).map ((resLT n).map b)).app _
    rw [← NatTrans.comp_app, ← Functor.map_comp, L.hbot]
  rw [Category.assoc, h1]
  exact congrArg Action.Hom.hom (matchMap_naturality n b)

/-- The bottom map of the rank-`n` square: `B(n₊) → Y(n₊) ×_{M_n Y} M_n X`. -/
noncomputable def botMap : actOf B n ⟶ relMatchAct n p where
  hom := pullback.lift (b.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) ((matchMap n B).hom ≫
    ((cskLT n).map L.φ).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) (botMap_w L)
  comm σ := by
    apply pullback.hom_ext
    · change (B.map σ.asIso.hom ≫ _) ≫ pullback.fst _ _ = (_ ≫ relMatchTgtρ n p σ) ≫ pullback.fst _ _
      simp only [relMatchTgtρ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact b.naturality σ.asIso.hom
    · change (B.map σ.asIso.hom ≫ _) ≫ pullback.snd _ _ = (_ ≫ relMatchTgtρ n p σ) ≫ pullback.snd _ _
      simp only [relMatchTgtρ, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      have e1 := (actMap ((cskLT n).map L.φ) n).comm σ
      have e2 := (matchMap n B).comm σ
      change ((matchAct n B).ρ σ).asHom ≫ ((cskLT n).map L.φ).app _ =
        ((cskLT n).map L.φ).app _ ≫ ((matchAct n X).ρ σ).asHom at e1
      rw [← e1, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) e2

include sq in
lemma square : lamAct n i ≫ botMap L = topMap L ≫ muAct n p := by
  apply Action.Hom.ext
  change relLatch n i ≫ (botMap L).hom = (topMap L).hom ≫ relMatch n p
  apply pushout.hom_ext <;> apply pullback.hom_ext
  · simp only [botMap, topMap, Category.assoc, inl_relLatch_assoc, pullback.lift_fst,
      pushout.inl_desc_assoc, relMatch_fst]
    exact (congrArg (fun φ => NatTrans.app φ (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) sq).symm
  · simp only [botMap, topMap, Category.assoc, inl_relLatch_assoc, pullback.lift_snd,
      pushout.inl_desc_assoc, relMatch_snd]
    have h1 := congrArg Action.Hom.hom (matchMap_naturality n i)
    have h2 := congrArg Action.Hom.hom (matchMap_naturality n t)
    change i.app _ ≫ (matchMap n B).hom = (matchMap n A).hom ≫ (matchFunctor n A i).hom at h1
    change t.app _ ≫ (matchMap n X).hom = (matchMap n A).hom ≫ (matchFunctor n A t).hom at h2
    rw [reassoc_of% h1, h2]
    congr 1
    change ((cskLT n).map ((resLT n).map i)).app _ ≫ ((cskLT n).map L.φ).app _ =
      ((cskLT n).map ((resLT n).map t)).app _
    rw [← NatTrans.comp_app, ← Functor.map_comp, L.htop]
  · simp only [botMap, topMap, Category.assoc, inr_relLatch_assoc, pullback.lift_fst,
      pushout.inr_desc_assoc, relMatch_fst]
    have h1 := congrArg Action.Hom.hom (latchMap_naturality n b)
    have h2 := congrArg Action.Hom.hom (latchMap_naturality n p)
    change (latchFunctor n B b).hom ≫ (latchMap n Y).hom = (latchMap n B).hom ≫ b.app _ at h1
    change (latchFunctor n X p).hom ≫ (latchMap n Y).hom = (latchMap n X).hom ≫ p.app _ at h2
    rw [← h1, ← h2, ← Category.assoc]
    congr 1
    change ((skLT n).map ((resLT n).map b)).app _ =
      ((skLT n).map L.φ).app _ ≫ ((skLT n).map ((resLT n).map p)).app _
    rw [← NatTrans.comp_app, ← Functor.map_comp, L.hbot]
  · simp only [botMap, topMap, Category.assoc, inr_relLatch_assoc, pullback.lift_snd,
      pushout.inr_desc_assoc, relMatch_snd]
    apply latch_hom_ext
    intro j
    apply match_hom_ext
    intro q
    simp only [Category.assoc]
    have e1 : latchι n B j ≫ (latchMap n B).hom ≫ (matchMap n B).hom ≫ matchπ n B q =
        B.map (j.hom ≫ q.hom) := latchToMatch_component n B j q
    have e2 : latchι n X j ≫ (latchMap n X).hom ≫ (matchMap n X).hom ≫ matchπ n X q =
        X.map (j.hom ≫ q.hom) := latchToMatch_component n X j q
    have e3 := tMatchπ_map (D := (resLT n).obj B) L.φ q
    have e4 := tLatchι_map (D := (resLT n).obj B) L.φ j
    change ((cskLT n).map L.φ).app _ ≫ matchπ n X q = matchπ n B q ≫ L.φ.app q.right at e3
    change latchι n B j ≫ ((skLT n).map L.φ).app _ = L.φ.app j.left ≫ latchι n X j at e4
    rw [e3, reassoc_of% e1, reassoc_of% e4, e2]
    exact L.φ.naturality (ObjectProperty.homMk (j.hom ≫ q.hom))

variable (hL : HasLiftingProperty (lamAct n i) (muAct n p))

include hL sq L in
/-- The rank-`n` component: a lift in the square of `Σₙ`-objects. -/
noncomputable def zLift : actOf B n ⟶ actOf X n :=
  haveI := hL
  (CommSq.mk (square sq L).symm).lift

lemma zLift_left : lamAct n i ≫ zLift sq L hL = topMap L := by
  haveI := hL
  exact (CommSq.mk (square sq L).symm).fac_left

lemma zLift_right : zLift sq L hL ≫ muAct n p = botMap L := by
  haveI := hL
  exact (CommSq.mk (square sq L).symm).fac_right

lemma zLift_inl : i.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) ≫ (zLift sq L hL).hom = t.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) := by
  have h := congrArg (fun k => pushout.inl _ _ ≫ Action.Hom.hom k) (zLift_left sq L hL)
  simp only [Action.comp_hom] at h
  change pushout.inl _ _ ≫ relLatch n i ≫ _ = pushout.inl _ _ ≫ pushout.desc _ _ _ at h
  rwa [inl_relLatch_assoc, pushout.inl_desc] at h

lemma zLift_inr : (latchMap n B).hom ≫ (zLift sq L hL).hom =
    ((skLT n).map L.φ).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) ≫ (latchMap n X).hom := by
  have h := congrArg (fun k => pushout.inr _ _ ≫ Action.Hom.hom k) (zLift_left sq L hL)
  simp only [Action.comp_hom] at h
  change pushout.inr _ _ ≫ relLatch n i ≫ _ = pushout.inr _ _ ≫ pushout.desc _ _ _ at h
  rwa [inr_relLatch_assoc, pushout.inr_desc] at h

lemma zLift_fst : (zLift sq L hL).hom ≫ p.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) = b.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) := by
  have h := congrArg (fun k => Action.Hom.hom k ≫ pullback.fst _ _) (zLift_right sq L hL)
  simp only [Action.comp_hom] at h
  change (_ ≫ relMatch n p) ≫ pullback.fst _ _ = pullback.lift _ _ _ ≫ pullback.fst _ _ at h
  rwa [Category.assoc, relMatch_fst, pullback.lift_fst] at h

lemma zLift_snd : (zLift sq L hL).hom ≫ (matchMap n X).hom =
    (matchMap n B).hom ≫ ((cskLT n).map L.φ).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) := by
  have h := congrArg (fun k => Action.Hom.hom k ≫ pullback.snd _ _) (zLift_right sq L hL)
  simp only [Action.comp_hom] at h
  change (_ ≫ relMatch n p) ≫ pullback.snd _ _ = pullback.lift _ _ _ ≫ pullback.snd _ _ at h
  rwa [Category.assoc, relMatch_snd, pullback.lift_snd] at h

/-- The morphism of extension data given by the lower filler and the rank-`n` lift. -/
noncomputable def extMor : (extRes.{u} n).obj ((resLT (n + 1)).obj B) ⟶
    (extRes.{u} n).obj ((resLT (n + 1)).obj X) where
  φ := L.φ
  z := zLift sq L hL
  wa := Action.Hom.ext ((congrArg (· ≫ (zLift sq L hL).hom) (extRes_res_a n B)).trans
    ((zLift_inr sq L hL).trans (congrArg (_ ≫ ·) (extRes_res_a n X).symm)))
  wb := Action.Hom.ext ((congrArg ((zLift sq L hL).hom ≫ ·) (extRes_res_b n X)).trans
    ((zLift_snd sq L hL).trans (congrArg (· ≫ _) (extRes_res_b n B).symm)))

/-- The extended filler on ranks `≤ n`. -/
noncomputable def pliftSucc : PLift i p t b (n + 1) where
  φ := (extRes.{u} n).preimage (extMor sq L hL)
  htop := (extRes.{u} n).map_injective (by
    rw [Functor.map_comp, Functor.map_preimage]
    refine ExtData.hom_ext ?_ (Action.Hom.ext ?_)
    · exact L.htop
    · exact zLift_inl sq L hL)
  hbot := (extRes.{u} n).map_injective (by
    rw [Functor.map_comp, Functor.map_preimage]
    refine ExtData.hom_ext ?_ (Action.Hom.ext ?_)
    · exact L.hbot
    · exact zLift_fst sq L hL)

lemma pliftSucc_low (Z : FinPtLT n) :
    (pliftSucc sq L hL).φ.app ⟨Z.obj, Nat.lt_succ_of_lt Z.property⟩ = L.φ.app Z := by
  have h := (extRes.{u} n).map_preimage (extMor sq L hL)
  exact congrArg (fun k => k.φ.app Z) h

end Step

variable (hL : ∀ n, HasLiftingProperty (lamAct n i) (muAct n p))

include sq hL in
/-- The fillers on all truncations. -/
noncomputable def plift (k : ℕ) : PLift i p t b k :=
  Nat.rec (motive := fun k => PLift i p t b k) (plift0 i p t b)
    (fun n L => pliftSucc sq L (hL n)) k

lemma plift_compat {k c : ℕ} (hkc : k ≤ c) (Z : StableAdams.GammaSpaceHomotopyTheory.FinPt) (hZ : Z.n < k) :
    (plift sq hL c).φ.app ⟨Z, lt_of_lt_of_le hZ hkc⟩ = (plift sq hL k).φ.app ⟨Z, hZ⟩ := by
  induction c, hkc using Nat.le_induction with
  | base => rfl
  | succ c hkc ih =>
    exact (pliftSucc_low sq (plift sq hL c) (hL c) ⟨Z, lt_of_lt_of_le hZ hkc⟩).trans ih

/-- The assembled natural filler. -/
noncomputable def fillNat : B ⟶ X where
  app Z := (plift sq hL (Z.n + 1)).φ.app ⟨Z, Nat.lt_succ_self _⟩
  naturality Z W f := by
    have hZ : Z.n < max Z.n W.n + 1 := Nat.lt_succ_of_le (le_max_left _ _)
    have hW : W.n < max Z.n W.n + 1 := Nat.lt_succ_of_le (le_max_right _ _)
    rw [← plift_compat sq hL (Nat.succ_le_succ (le_max_left Z.n W.n)) Z (Nat.lt_succ_self _),
      ← plift_compat sq hL (Nat.succ_le_succ (le_max_right Z.n W.n)) W (Nat.lt_succ_self _)]
    exact (plift sq hL (max Z.n W.n + 1)).φ.naturality
      (ObjectProperty.homMk f : (⟨Z, hZ⟩ : FinPtLT _) ⟶ ⟨W, hW⟩)

lemma fillNat_left : i ≫ fillNat sq hL = t :=
  NatTrans.ext (funext fun Z =>
    congrArg (fun φ => NatTrans.app φ (⟨Z, Nat.lt_succ_self _⟩ : FinPtLT (Z.n + 1)))
      (plift sq hL (Z.n + 1)).htop)

lemma fillNat_right : fillNat sq hL ≫ p = b :=
  NatTrans.ext (funext fun Z =>
    congrArg (fun φ => NatTrans.app φ (⟨Z, Nat.lt_succ_self _⟩ : FinPtLT (Z.n + 1)))
      (plift sq hL (Z.n + 1)).hbot)

end Square

/-- **Degreewise lifting.** If every rank-`n` square of `Σₙ`-objects with left side `λ_n(i)` and
right side `μ_n(p)` has a lift, then `i` has the left lifting property against `p`. -/
theorem hasLiftingProperty_of_degreewise {A B X Y : GammaSpace.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hL : ∀ n, HasLiftingProperty (lamAct n i.hom) (muAct n p.hom)) : HasLiftingProperty i p where
  sq_hasLift {t b} sq := by
    have sq' : t.hom ≫ p.hom = i.hom ≫ b.hom := congrArg (fun k => k.hom) sq.w
    exact ⟨⟨{ l := ObjectProperty.homMk (fillNat sq' hL)
              fac_left := ObjectProperty.hom_ext _ (fillNat_left sq' hL)
              fac_right := ObjectProperty.hom_ext _ (fillNat_right sq' hL) }⟩⟩

lemma hasLiftingProperty_rank_zero {A B X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}} (hA : IsReduced A)
    (hB : IsReduced B) (i : A ⟶ B) (p : X ⟶ Y) : HasLiftingProperty (lamAct 0 i) (muAct 0 p) := by
  have := isIso_relLatch_zero hA hB i
  have : IsIso (lamAct 0 i) := Action.isIso_of_hom_isIso _
  infer_instance

/-- **BF lifting, cofibrations against trivial fibrations.** -/
theorem bf_lift_cof_trivFib {A B X Y : GammaSpace.{u}} (i : A ⟶ B) (p : X ⟶ Y) (hi : BFCof i)
    (hp : BFFib p) (hw : BFWeak p) : HasLiftingProperty i p :=
  hasLiftingProperty_of_degreewise i p fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hasLiftingProperty_rank_zero A.property B.property i.hom p.hom
    · have h := (trivClass_fib p).1 ⟨hp, hw⟩ n hn
      exact GroupModel.ptGLift (lamAct n i.hom) (hi n hn) (muAct n p.hom) h

/-- **BF lifting, trivial cofibrations against fibrations.** -/
theorem bf_lift_trivCof_fib {A B X Y : GammaSpace.{u}} (i : A ⟶ B) (p : X ⟶ Y) (hi : BFCof i)
    (hw : BFWeak i) (hp : BFFib p) : HasLiftingProperty i p :=
  hasLiftingProperty_of_degreewise i p fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hasLiftingProperty_rank_zero A.property B.property i.hom p.hom
    · have h := (trivClass_cof i).1 ⟨hi, hw⟩ n hn
      exact GroupModel.ptGLiftTriv (lamAct n i.hom) h.1 h.2 (muAct n p.hom) (hp n)

end StableAdams.SectionedFibrationClassification.BFGamma
