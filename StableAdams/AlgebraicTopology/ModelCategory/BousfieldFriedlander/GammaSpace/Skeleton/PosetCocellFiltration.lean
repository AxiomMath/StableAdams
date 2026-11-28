module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.PosetCellFiltration
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative cocell filtrations of limits over finite posets

The dual of `PosetReedy.lean`: for `D ⊆ P`, `limD D A` is the limit of `A` restricted to `D`;
removing a minimal element `t` of `D` whose strict upper set lies in `D' = D \ {t}` exhibits
`lim_D A = lim_{D'} A ×_{lim_{>t} A} A(t)` (`isPullback_step`), and `lim_D f` is obtained from
`lim_{D'} f` by a base change composed with a base change of the relative matching map
`A(t) → B(t) ×_{M_t B} M_t A` (`relCoCell_step`). By induction (`limF_mem`), for a class stable
under base change and composition and containing isomorphisms (e.g. any `rlp`), membership of
all relative matching maps over a finite up-closed set gives membership of `lim_D f`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

section Step

variable {C : Type*} [Category C] [HasPullbacks C] (T : MorphismProperty C)
  [T.IsStableUnderBaseChange] [T.IsStableUnderComposition]

/-- **Relative cocell step.** Given pullback squares `X_A = X'_A ×_{M_A} A_t` and
`X_B = X'_B ×_{M_B} B_t` and a compatible map between them, if `f' : X'_A → X'_B` and the
relative matching map `A_t → B_t ×_{M_B} M_A` lie in `T`, so does `f : X_A → X_B`. -/
theorem relCoCell_step {XA X'A At MA XB X'B Bt MB : C}
    {jA : XA ⟶ X'A} {kA : XA ⟶ At} {lA : X'A ⟶ MA} {iA : At ⟶ MA}
    {jB : XB ⟶ X'B} {kB : XB ⟶ Bt} {lB : X'B ⟶ MB} {iB : Bt ⟶ MB}
    (sqA : IsPullback jA kA lA iA) (sqB : IsPullback jB kB lB iB)
    (f : XA ⟶ XB) (f' : X'A ⟶ X'B) (ft : At ⟶ Bt) (fM : MA ⟶ MB)
    (h1 : f' ≫ lB = lA ≫ fM) (h2 : ft ≫ iB = iA ≫ fM) (h3 : f ≫ jB = jA ≫ f')
    (h4 : f ≫ kB = kA ≫ ft)
    (hf' : T f') (hμ : T (pullback.lift ft iA h2 : At ⟶ pullback iB fM)) : T f := by
  let v : pullback jB f' ⟶ XB := pullback.fst jB f'
  let u : XA ⟶ pullback jB f' := pullback.lift f jA h3
  have huv : u ≫ v = f := pullback.lift_fst _ _ _
  have hv : T v := MorphismProperty.pullback_fst (P := T) jB f' hf'
  let w : pullback jB f' ⟶ pullback iB fM :=
    pullback.lift (pullback.fst jB f' ≫ kB) (pullback.snd jB f' ≫ lA) (by
      rw [Category.assoc, ← sqB.w, ← Category.assoc, pullback.condition, Category.assoc, h1,
        Category.assoc])
  have top : IsPullback (pullback.snd jB f') (pullback.fst jB f' ≫ kB) (f' ≫ lB) iB :=
    (IsPullback.of_hasPullback jB f').flip.paste_vert sqB
  have top' : IsPullback (pullback.snd jB f') (w ≫ pullback.fst iB fM) (lA ≫ fM) iB := by
    rw [pullback.lift_fst, ← h1]; exact top
  have S1 : IsPullback (pullback.snd jB f') w lA (pullback.snd iB fM) :=
    IsPullback.of_bot top' (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback iB fM).flip
  have sA : IsPullback (u ≫ pullback.snd jB f') kA lA
      (pullback.lift ft iA h2 ≫ pullback.snd iB fM) := by
    rw [pullback.lift_snd, pullback.lift_snd]; exact sqA
  have hp : u ≫ w = kA ≫ pullback.lift ft iA h2 := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, huv, Category.assoc,
        pullback.lift_fst, h4]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, pullback.lift_snd, sqA.w]
  have S2 : IsPullback u kA w (pullback.lift ft iA h2) := IsPullback.of_right sA hp S1
  have hu : T u := MorphismProperty.IsStableUnderBaseChange.of_isPullback S2.flip hμ
  rw [← huv]
  exact T.comp_mem _ _ hu hv

end Step

variable {P : Type} [PartialOrder P]

/-- `lim_D A`. -/
noncomputable abbrev limD (D : Set P) (A : P ⥤ PtSSet.{u}) : PtSSet.{u} := limit (restr D A)

/-- The limit projection at `p ∈ D`. -/
noncomputable def πD (D : Set P) (A : P ⥤ PtSSet.{u}) (p : P) (hp : p ∈ D) :
    limD D A ⟶ A.obj p :=
  limit.π (restr D A) ⟨p, hp⟩

variable (A B : P ⥤ PtSSet.{u})

@[reassoc]
lemma πD_w (D : Set P) {p q : P} (hp : p ∈ D) (hq : q ∈ D) (h : p ≤ q) :
    πD D A p hp ≫ A.map (homOfLE h) = πD D A q hq :=
  limit.w (restr D A) (homOfLE h : (⟨p, hp⟩ : Sub D) ⟶ ⟨q, hq⟩)

lemma limD_hom_ext (D : Set P) {Z : PtSSet.{u}} {g h : Z ⟶ limD D A}
    (w : ∀ p hp, g ≫ πD D A p hp = h ≫ πD D A p hp) : g = h :=
  limit.hom_ext fun p => w p.1 p.2

/-- The restriction `lim_E A → lim_D A` for `D ⊆ E`. -/
noncomputable def limMap {D E : Set P} (hDE : D ⊆ E) : limD E A ⟶ limD D A :=
  limit.lift (restr D A)
    { pt := limD E A
      π := { app := fun p => πD E A p.1 (hDE p.2)
             naturality := fun p q g => by
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
               exact (πD_w A E (hDE p.2) (hDE q.2) (leOfHom g)).symm } }

@[reassoc (attr := simp)]
lemma limMap_πD {D E : Set P} (hDE : D ⊆ E) (p : P) (hp : p ∈ D) :
    limMap A hDE ≫ πD D A p hp = πD E A p (hDE hp) :=
  limit.lift_π _ _

variable {A B}

/-- `lim_D f`. -/
noncomputable def limF (D : Set P) (f : A ⟶ B) : limD D A ⟶ limD D B :=
  lim.map (Functor.whiskerLeft (subι D) f)

@[reassoc (attr := simp)]
lemma limF_πD (D : Set P) (f : A ⟶ B) (p : P) (hp : p ∈ D) :
    limF D f ≫ πD D B p hp = πD D A p hp ≫ f.app p :=
  limMap_π _ _

lemma limMap_limF {D E : Set P} (hDE : D ⊆ E) (f : A ⟶ B) :
    limF E f ≫ limMap B hDE = limMap A hDE ≫ limF D f :=
  limD_hom_ext B D fun p hp => by simp

/-- The elements strictly above `t`. -/
def above (t : P) : Set P := {q | t < q}

variable (A)

/-- The local matching map `A(t) → lim_{>t} A`. -/
noncomputable def matchP (t : P) : A.obj t ⟶ limD (above t) A :=
  limit.lift (restr (above t) A)
    { pt := A.obj t
      π := { app := fun q => A.map (homOfLE (le_of_lt q.2))
             naturality := fun p q g => by
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
               exact (map_comp_le A (le_of_lt p.2) (leOfHom g)).symm } }

@[reassoc (attr := simp)]
lemma matchP_πD (t q : P) (hq : q ∈ above t) :
    matchP A t ≫ πD (above t) A q hq = A.map (homOfLE (le_of_lt hq)) :=
  limit.lift_π _ _

variable {A}

lemma matchP_nat (t : P) (f : A ⟶ B) :
    f.app t ≫ matchP B t = matchP A t ≫ limF (above t) f :=
  limD_hom_ext B _ fun q hq => by
    rw [Category.assoc, matchP_πD, Category.assoc, limF_πD, matchP_πD_assoc]
    exact (f.naturality _).symm

/-- The local relative matching map `A(t) → B(t) ×_{M_t B} M_t A`. -/
noncomputable def relMatchP (t : P) (f : A ⟶ B) :
    A.obj t ⟶ pullback (matchP B t) (limF (above t) f) :=
  pullback.lift (f.app t) (matchP A t) (matchP_nat t f)

/-! ### The cocell-attachment pullback -/

section Pullback

variable (A)

open Classical in
/-- The lifted map into `lim_D A` for the cocell-attachment square. -/
noncomputable def stepLift {D D' : Set P} {t : P}
    (hcov : ∀ q ∈ D, q ≠ t → q ∈ D') (habove : above t ⊆ D') (hmin : ∀ q ∈ D, q ≤ t → q = t)
    (s : PullbackCone (limMap A habove) (matchP A t)) :
    s.pt ⟶ limD D A :=
  limit.lift (restr D A)
    { pt := s.pt
      π := { app := fun q => if h : q.1 = t then s.snd ≫ A.map (homOfLE h.ge)
                else s.fst ≫ πD D' A q.1 (hcov q.1 q.2 h)
             naturality := by
               intro q q' g
               have hle : q.1 ≤ q'.1 := leOfHom g
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
               change _ = _ ≫ A.map (homOfLE hle)
               by_cases h : q.1 = t
               · by_cases h' : q'.1 = t
                 · rw [dite_eq_left h', dite_eq_left h, Category.assoc, map_comp_le]
                 · rw [dite_eq_left h, dite_eq_right h', Category.assoc, map_comp_le]
                   have hlt : q'.1 ∈ above t := lt_of_le_of_ne (h ▸ hle) (Ne.symm h')
                   have e1 := limMap_πD A habove q'.1 hlt
                   rw [← e1, ← Category.assoc, s.condition, Category.assoc, matchP_πD]
               · have h' : q'.1 ≠ t := fun h' => h (hmin q.1 q.2 (h' ▸ hle))
                 rw [dite_eq_right h', dite_eq_right h, Category.assoc, πD_w A D' _ _ hle] } }

open Classical in
lemma stepLift_πD {D D' : Set P} {t : P}
    (hcov : ∀ q ∈ D, q ≠ t → q ∈ D') (habove : above t ⊆ D') (hmin : ∀ q ∈ D, q ≤ t → q = t)
    (s : PullbackCone (limMap A habove) (matchP A t)) (p : P) (hp : p ∈ D) :
    stepLift A hcov habove hmin s ≫ πD D A p hp =
      if h : p = t then s.snd ≫ A.map (homOfLE h.ge)
      else s.fst ≫ πD D' A p (hcov p hp h) :=
  limit.lift_π _ _

lemma pb_step_comm {D D' : Set P} {t : P} (htD : t ∈ D) (hD'D : D' ⊆ D)
    (habove : above t ⊆ D') :
    limMap A hD'D ≫ limMap A habove = πD D A t htD ≫ matchP A t :=
  limD_hom_ext A _ fun q hq => by
    rw [Category.assoc, limMap_πD, limMap_πD, Category.assoc, matchP_πD, πD_w]

/-- The cocell-attachment square is a pullback. -/
theorem isPullback_step {D D' : Set P} {t : P} (htD : t ∈ D) (hD'D : D' ⊆ D) (htD' : t ∉ D')
    (hcov : ∀ q ∈ D, q ≠ t → q ∈ D') (habove : above t ⊆ D') (hmin : ∀ q ∈ D, q ≤ t → q = t) :
    IsPullback (limMap A hD'D) (πD D A t htD) (limMap A habove) (matchP A t) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (pb_step_comm A htD hD'D habove)
    (fun s => stepLift A hcov habove hmin s) ?_ ?_ ?_)
  · intro s
    apply limD_hom_ext A D'
    intro p hp
    have hpt : p ≠ t := fun e => htD' (e ▸ hp)
    rw [Category.assoc, limMap_πD, stepLift_πD, dite_eq_right hpt]
  · intro s
    rw [stepLift_πD, dite_eq_left rfl, map_le_refl, Category.comp_id]
  · intro s m h1 h2
    apply limD_hom_ext A D
    intro p hp
    rw [stepLift_πD]
    by_cases hpt : p = t
    · subst hpt
      rw [dite_eq_left rfl, map_le_refl, Category.comp_id]
      exact h2
    · rw [dite_eq_right hpt, ← h1, Category.assoc, limMap_πD A hD'D]

end Pullback

/-! ### Induction over finite up-closed sets -/

section Induction

variable (T : MorphismProperty PtSSet.{u}) [T.IsStableUnderBaseChange]
  [T.IsStableUnderComposition]

theorem limF_step {D D' : Set P} {t : P} (htD : t ∈ D) (hD'D : D' ⊆ D) (htD' : t ∉ D')
    (hcov : ∀ q ∈ D, q ≠ t → q ∈ D') (habove : above t ⊆ D') (hmin : ∀ q ∈ D, q ≤ t → q = t)
    (f : A ⟶ B) (hf' : T (limF D' f)) (hμ : T (relMatchP t f)) : T (limF D f) :=
  relCoCell_step T (isPullback_step A htD hD'D htD' hcov habove hmin)
    (isPullback_step B htD hD'D htD' hcov habove hmin) (limF D f) (limF D' f) (f.app t)
    (limF (above t) f) (limMap_limF habove f) (matchP_nat t f) (limMap_limF hD'D f)
    (limF_πD D f t htD) hf' hμ

instance isIso_limF_empty (f : A ⟶ B) : IsIso (limF (∅ : Set P) f) := by
  have : IsEmpty (Sub (∅ : Set P)) := ⟨fun p => p.2⟩
  refine ⟨⟨limit.lift _ ⟨_, fun p => (IsEmpty.false p).elim, fun p => (IsEmpty.false p).elim⟩,
    limit.hom_ext fun p => (IsEmpty.false p).elim,
    limit.hom_ext fun p => (IsEmpty.false p).elim⟩⟩

/-- **Relative cocell filtration.** If every relative matching map of `f` over a finite
up-closed set `D` lies in `T`, then `lim_D f ∈ T`. -/
theorem limF_mem [DecidableEq P] (hT : ∀ {X Y : PtSSet.{u}} (g : X ⟶ Y), IsIso g → T g)
    (f : A ⟶ B) : ∀ (D : Finset P), (∀ q ∈ D, ∀ r, q ≤ r → r ∈ D) →
      (∀ t ∈ D, T (relMatchP t f)) → T (limF (↑D : Set P) f) := by
  intro D
  induction D using Finset.strongInduction
  rename_i D ih
  intro hup hmu
  rcases D.eq_empty_or_nonempty with rfl | hne
  · have : IsIso (limF (↑(∅ : Finset P) : Set P) f) := by
      rw [Finset.coe_empty]; infer_instance
    exact hT _ this
  obtain ⟨t, htD, htmin⟩ := Finset.exists_minimal hne
  have hmin : ∀ q ∈ (↑D : Set P), q ≤ t → q = t := fun q hq hqt =>
    le_antisymm hqt (htmin hq hqt)
  have hsub : D.erase t ⊂ D := Finset.erase_ssubset htD
  have hup' : ∀ q ∈ D.erase t, ∀ r, q ≤ r → r ∈ D.erase t := by
    intro q hq r hqr
    rw [Finset.mem_erase] at hq ⊢
    refine ⟨fun e => hq.1 ?_, hup q hq.2 r hqr⟩
    subst e
    exact hmin q hq.2 hqr
  have ih' := ih (D.erase t) hsub hup' (fun t' ht' => hmu t' (Finset.mem_of_mem_erase ht'))
  refine limF_step T (A := A) (B := B) (D' := ↑(D.erase t)) htD ?_ ?_ ?_ ?_ ?_ f ih'
    (hmu t htD)
  · intro q hq; exact Finset.mem_of_mem_erase hq
  · intro h; simp at h
  · intro q hq hqt; exact Finset.mem_erase.mpr ⟨hqt, hq⟩
  · intro q hq
    exact Finset.mem_erase.mpr ⟨ne_of_gt hq, hup t htD q (le_of_lt hq)⟩
  · exact hmin

end Induction

end StableAdams.SectionedFibrationClassification.BFGamma
