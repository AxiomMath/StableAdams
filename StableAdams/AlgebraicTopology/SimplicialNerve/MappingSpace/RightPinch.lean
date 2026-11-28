module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Full
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller

@[expose] public section

/-!
# The right pinch is `ρ*`

Under `Map^R_{N_hc C}(x, y) ≅ R_{S₊} K` and `Map_{N_hc C}(x, y) ≅ R_W K`, the actual right-pinch map
(precomposition with the prism-to-cone map `(i, 0) ↦ i`, `(i, 1) ↦ n + 1`) is `ρ*`: on a mixed interval
of a prism chain the pinch collapses the top vertices to the final vertex and keeps the bottom chain,
so the resulting positive normal flag is the bottom flag of the pair, and the top flag is forgotten.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentMapRes

universe v u

open SSet CubeNerve Binerve Pinched MappingSpace CoherentHorn

section NfFlag

variable {α : Type v} [LinearOrder α] [OrderBot α] {m : ℕ} (c : Fin m → α)

lemma mem_insert_lin {β : Type*} [LinearOrder β] (a b : β) (S : Finset β) : a ∈ insert b S ↔ a = b ∨ a ∈ S :=
  Finset.mem_insert

lemma nf_eq_fflag {U : SimplexCategoryᵒᵖ} (X : (cube.{v} m).obj U) :
    nf c X = fflag (fun t => insert ⊥ (Aset c X t)) (fun _ _ h => Aset_mono c X h) (Finset.insert_nonempty _ _) := rfl

end NfFlag

section PinchFlag

variable {n q : ℕ} (z : Fin (q + 1) →o Fin (n + 1) × Fin 2)

/-- The chain of the pinch of a prism chain. -/
def pz : Fin (q + 1) →o Fin (n + 2) :=
  ⟨fun t => pinchFun n (z t).1 (z t).2, fun _ _ h => pinchFun_mono n (z.monotone h).1 (z.monotone h).2⟩

/-- The pinch chain as a morphism `[q] → [n + 1]`. -/
def pzHom : ⦋q⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.Hom.mk (pz z)

lemma pz_bot {t : Fin (q + 1)} (h : (z t).2 = 0) : pz z t = (z t).1.castSucc := by
  change pinchFun n _ _ = _; unfold pinchFun; rw [ite_eq_left h]

lemma pz_top {t : Fin (q + 1)} (h : (z t).2 = 1) : pz z t = Fin.last _ := by
  change pinchFun n _ _ = _; unfold pinchFun; rw [ite_eq_right (by rw [h]; decide)]

lemma pos_eq_pz {i : Fin n} {t : Fin (q + 1)} :
    pos.{v} i = ULift.up (pz z t) ↔ (z t).2 = 0 ∧ (z t).1 = i.succ := by
  rcases snd_eq_zero_or_one (z t).2 with h | h
  · rw [pz_bot z h]
    constructor
    · intro e; exact ⟨h, (Fin.castSucc_injective _ (congrArg ULift.down e)).symm⟩
    · rintro ⟨-, e⟩; rw [e]
  · rw [pz_top z h]
    constructor
    · intro e; exact absurd (congrArg ULift.down e) (Fin.castSucc_lt_last _).ne
    · rintro ⟨e, -⟩; rw [h] at e; exact absurd e (by decide)

/-- **The pinch keeps the bottom flag**: on a mixed interval, the positive normal form of the pinched
cube point is the bottom flag of the pair. -/
lemma pinch_flag (a b : T.{v} q) (h : a.as ≤ b.as) (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1)
    (hpb : (pz z b.as.down) = Fin.last (n + 1)) :
    dir (pz z).uliftMap a b h ≫ pad (ULift.up (pz z a.as.down)) (ULift.up (pz z b.as.down)) hpb ≫ nfU n =
      Mz (n := n) z a b ha hb ≫ rhoU n := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => ?_)
  set Y := (pad (ULift.up (pz z a.as.down)) (ULift.up (pz z b.as.down)) hpb).app U
    ((dir (pz z).uliftMap a b h).app U X) with hYd
  change nf lab Y = fflag (botS z a b X) (botS_mono X) (botS_ne X 0)
  rw [nf_eq_fflag lab Y]
  have hYv : ∀ (i : Fin n) (t : Fin (U.unop.len + 1)), ival (Y i) t = 1 ↔
      (∃ s : CubeNerve.Int a.as b.as, (z s.1.down).2 = 0 ∧ (z s.1.down).1 = i.succ ∧
        ULift.up (pz z a.as.down) < pos.{v} i ∧ ival (cv X s) t = 1) ∨ pos.{v} i = ULift.up (pz z a.as.down) := by
    intro i t
    rw [hYd]
    refine Iff.trans (Eq.to_iff (congrArg (· = (1 : Fin 2)) (ival_pad (ULift.up (pz z a.as.down))
      (ULift.up (pz z b.as.down)) hpb ((dir (pz z).uliftMap a b h).app U X) i t))) ?_
    dsimp only
    split_ifs with h1 h2
    · refine Iff.trans (ival_dir_one (pz z).uliftMap a b h X ⟨pos i, h1, pos_lt_of.{v} hpb i⟩ t) ?_
      constructor
      · rintro ⟨s, hs, h3⟩
        have := (pos_eq_pz z (i := i) (t := s.1.down)).1 hs.symm
        exact Or.inl ⟨s, this.1, this.2, h1, h3⟩
      · rintro (⟨s, hs1, hs2, -, h3⟩ | h3)
        · refine ⟨s, ?_, h3⟩
          exact ((pos_eq_pz z (i := i) (t := s.1.down)).2 ⟨hs1, hs2⟩).symm
        · exact absurd h1 (by rw [h3]; exact lt_irrefl _)
    · exact ⟨fun _ => Or.inr h2, fun _ => rfl⟩
    · refine ⟨fun e => absurd (show (0 : Fin 2) = 1 from e) (by decide), ?_⟩
      rintro (⟨s, -, -, h3, -⟩ | h3)
      · exact absurd h3 h1
      · exact absurd h3 h2
  refine (fflag_eq_of_sub _ _ _ _ _ _ (fun t l hl => ?_) (ULift.up (z a.as.down).1) (mem_botS.2 (Or.inl rfl))
    (fun t l hl hn => ?_)).symm
  · rw [mem_insert_lin]
    by_cases hl0 : l = ⊥
    · exact Or.inl hl0
    right
    obtain ⟨i, hi⟩ := lab_surj l hl0
    refine (mem_Aset lab Y t l).2 ⟨i, ?_, hi⟩
    rw [hYv]
    rcases mem_botS.1 hl with hla | ⟨s, hs, h1, hsl⟩
    · right
      rw [pz_bot z ha]
      change ULift.up.{v} (i.succ.castSucc) = ULift.up.{v} (z a.as.down).1.castSucc
      rw [show i.succ = (z a.as.down).1 from congrArg ULift.down (hi.trans hla)]
    · by_cases he : (z s.1.down).1 = (z a.as.down).1
      · right
        rw [pz_bot z ha]
        change ULift.up.{v} (i.succ.castSucc) = ULift.up.{v} (z a.as.down).1.castSucc
        rw [show i.succ = (z a.as.down).1 from (congrArg ULift.down (hi.trans hsl.symm)).trans he]
      · have hlt : (z a.as.down).1 < (z s.1.down).1 :=
          lt_of_le_of_ne (z.monotone (show a.as.down ≤ s.1.down from s.2.1.le)).1 (Ne.symm he)
        have his : (z s.1.down).1 = i.succ := (congrArg ULift.down (hi.trans hsl.symm)).symm
        refine Or.inl ⟨s, hs, his, ?_, h1⟩
        rw [pz_bot z ha]
        change (z a.as.down).1.castSucc < i.succ.castSucc
        rw [Fin.castSucc_lt_castSucc_iff, ← his]; exact hlt
  · rcases (mem_insert_lin _ _ _).1 hl with rfl | hl
    · exact bot_le
    obtain ⟨i, hi1, rfl⟩ := (mem_Aset lab Y t l).1 hl
    rcases (hYv i t).1 hi1 with ⟨s, hs, his, -, h1⟩ | h3
    · exact absurd (mem_botS.2 (Or.inr ⟨s, hs, h1, ULift.ext his⟩)) hn
    · rw [pz_bot z ha] at h3
      change ULift.up.{v} i.succ ≤ ULift.up.{v} (z a.as.down).1
      have := Fin.castSucc_injective _ (congrArg ULift.down h3)
      rw [this]

end PinchFlag

lemma assoc_helper {C : Type*} [Category C] {P Q Q' R S T' T1 T2 T3 : C} (d : P ⟶ Q) (pd : Q ⟶ R) (nf' : R ⟶ S)
    (g : S ⟶ T') (m : P ⟶ Q') (rh : Q' ⟶ S) (e1 : T' = T1) (e : T1 = T2) (e2 : T' = T3) (e3 : T3 = T2)
    (hf : d ≫ pd ≫ nf' = m ≫ rh) :
    (d ≫ pd ≫ nf' ≫ g ≫ eqToHom e1) ≫ eqToHom e = (m ≫ (rh ≫ g) ≫ eqToHom e2) ≫ eqToHom e3 := by
  subst e1 e e2
  simp only [eqToHom_refl, Category.comp_id]
  rw [← Category.assoc pd, ← Category.assoc d, hf, Category.assoc]

section Pinch

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}

lemma Dg_f_id' (g : SpU.{v} n ⟶ KH x y) (a b : T.{v} (n + 1)) (h : a.as ≤ b.as)
    (hm : ¬ (b.as.down = Fin.last (n + 1) ∧ a.as.down ≠ Fin.last (n + 1))) :
    (Dg g).f a b h = toUnit _ ≫ eId SSet.{v} (ob x y n a) ≫
      eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (ob x y n a) q) (ob_same h hm)) :=
  dite_eq_right hm

lemma ob_pz {q : ℕ} (z : Fin (q + 1) →o Fin (n + 1) × Fin 2) (t : T.{v} q) :
    ob x y n ⟨ULift.up (pz z t.as.down)⟩ = obz x y z t := by
  rcases snd_eq_zero_or_one (z t.as.down).2 with h | h
  · rw [obz_bot h, ob_ne]
    change pz z t.as.down ≠ _
    rw [pz_bot z h]; exact (Fin.castSucc_lt_last _).ne
  · rw [obz_top h, ob_last]
    exact pz_top z h

/-- **The right pinch of `Ψ g` is `Ψ (ρ g)`.** -/
lemma rightPinch_Psi (g : SpU.{v} n ⟶ KH x y) :
    (rightPinch x y).app (op ⦋n⦌) (Psi g) = PsiF (rhoU n ≫ g) := by
  apply Subtype.ext
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨q⟩⟩ := U
  set z := chainOf w
  change (hcNerve.{v, u} O).map (pzHom z).op (Psi g).1 = Psiz x y z (rhoU n ≫ g)
  set φ : ULift.{v} (Fin (q + 1)) →o ULift.{v} (Fin (n + 2)) := (pz z).uliftMap
  refine eq_of_toData (obz x y z) (fun t => ob_pz z t) (fun _ => rfl) fun a b h => ?_
  have h1 : (toData _ O ((hcNerve.{v, u} O).map (pzHom z).op (Psi g).1)).f a b h =
      dir φ a b h ≫ (Dg g).f ⟨φ a.as⟩ ⟨φ b.as⟩ (φ.monotone h) :=
    (toData_comp φ (Psi g).1 a b h).trans (congrArg (dir φ a b h ≫ ·) (toData_ofData_f (Dg g) _ _ _))
  rw [h1]
  refine (?_ : _ = _).trans (congrArg (· ≫ eqToHom _) (toData_ofData_f (Dz x y z (rhoU n ≫ g)) a b h).symm)
  by_cases hm : (z a.as.down).2 = 0 ∧ (z b.as.down).2 = 1
  · have hpb : pz z b.as.down = Fin.last (n + 1) := pz_top z hm.2
    have hpa : (⟨φ a.as⟩ : T.{v} (n + 1)).as.down ≠ Fin.last (n + 1) := by
      change pz z a.as.down ≠ _; rw [pz_bot z hm.1]; exact (Fin.castSucc_lt_last _).ne
    rw [Dg_f_top g ⟨φ a.as⟩ ⟨φ b.as⟩ _ hpb hpa, Dz_f_mix _ a b h hm]
    exact assoc_helper _ _ _ _ _ _ _ _ _ _ (pinch_flag z a b h hm.1 hm.2 hpb)
  · have hm' : ¬ ((⟨φ b.as⟩ : T.{v} (n + 1)).as.down = Fin.last (n + 1) ∧
        (⟨φ a.as⟩ : T.{v} (n + 1)).as.down ≠ Fin.last (n + 1)) := by
      rintro ⟨hb', ha'⟩
      apply hm
      change pz z b.as.down = _ at hb'
      change pz z a.as.down ≠ _ at ha'
      constructor
      · rcases snd_eq_zero_or_one (z a.as.down).2 with h2 | h2
        · exact h2
        · exact absurd (pz_top z h2) ha'
      · rcases snd_eq_zero_or_one (z b.as.down).2 with h2 | h2
        · rw [pz_bot z h2] at hb'; exact absurd hb' (Fin.castSucc_lt_last _).ne
        · exact h2
    rw [Dg_f_id' g _ _ _ hm', Dz_f_id _ a b h hm]
    exact (congrArg (· ≫ eqToHom _) (comp_toUnit_assoc' _ _)).trans (idl_congr' (ob_pz z a) _ _ _ _)

/-- **The right pinch is `ρ*`**: under the identifications `Map^R ≅ R_{S₊} K` and `Map ≅ R_W K`, the
actual right-pinch map is `ρ*`. -/
theorem rightPinch_eq_rhoStar :
    rightPinch x y ≫ (fullMapIso (x := x) (y := y)).hom = (rightMapIso (x := x) (y := y)).hom ≫ rhoStar.{v, u} (KH x y) := by
  refine NatTrans.ext (funext fun U => ?_)
  ext σ
  apply ULift.ext
  obtain ⟨⟨n⟩⟩ := U
  change PhiW ((rightPinch x y).app (op ⦋n⦌) σ) = rhoU n ≫ Phi σ
  conv_lhs => rw [← Psi_Phi σ, rightPinch_Psi]
  exact PhiW_PsiF _

end Pinch

end CoherentMapRes

end StableAdams.SectionedFibrationClassification
