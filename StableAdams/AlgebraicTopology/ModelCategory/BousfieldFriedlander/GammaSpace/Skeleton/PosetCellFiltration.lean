module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Bound
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative cell filtrations of colimits over finite posets

Generic support for record `bf-gamma-skeletal-coskeletal-relative-filtrations`.

For a poset `P` and diagrams `A, B : P ⥤ PtSSet`, and a set `D ⊆ P`, `colD D A` is the colimit of
`A` restricted to `D`. For `t ∈ D` maximal with everything below `t` in `D' = D \ {t}`, the
square

  `colim_{<t} A → A(t)`, `colim_{<t} A → colim_{D'} A`, `→ colim_D A`

is a pushout (`isPushout_step`), and consequently (`colF_step`) the map `colim_D f` is obtained
from `colim_{D'} f` by a cobase change followed by a cobase change of the relative latching map
`A(t) ⨿_{L_t A} L_t B → B(t)`. By induction (`colF_mem`), for any class `T` stable under cobase
change and composition and containing isomorphisms (e.g. any `llp`), if every relative latching
map of `f` over a finite down-closed `D` lies in `T`, so does `colim_D f`.

No geometric cell structure and no coproduct (wedge) of cells is used: cells are attached one
at a time.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

/-! ### A pure cobase-change lemma -/

section Step

variable {C : Type*} [Category C] [HasPushouts C] (T : MorphismProperty C)
  [T.IsStableUnderCobaseChange] [T.IsStableUnderComposition]

/-- **Relative cell step.** Given pushout squares `X_A = X'_A ⨿_{L_A} A_t` and
`X_B = X'_B ⨿_{L_B} B_t` and a compatible map between them, if `f' : X'_A → X'_B` and the
relative latching map `A_t ⨿_{L_A} L_B → B_t` lie in `T`, so does `f : X_A → X_B`. -/
theorem relCell_step {LA X'A At XA LB X'B Bt XB : C}
    {lA : LA ⟶ X'A} {iA : LA ⟶ At} {jA : X'A ⟶ XA} {kA : At ⟶ XA}
    {lB : LB ⟶ X'B} {iB : LB ⟶ Bt} {jB : X'B ⟶ XB} {kB : Bt ⟶ XB}
    (sqA : IsPushout lA iA jA kA) (sqB : IsPushout lB iB jB kB)
    (fL : LA ⟶ LB) (f' : X'A ⟶ X'B) (ft : At ⟶ Bt) (f : XA ⟶ XB)
    (h1 : fL ≫ lB = lA ≫ f') (h2 : iA ≫ ft = fL ≫ iB) (h3 : f' ≫ jB = jA ≫ f)
    (h4 : ft ≫ kB = kA ≫ f)
    (hf' : T f') (hlam : T (pushout.desc ft iB h2 : pushout iA fL ⟶ Bt)) : T f := by
  -- `Q = X_A ⨿_{X'_A} X'_B`
  let u : XA ⟶ pushout jA f' := pushout.inl jA f'
  let v : pushout jA f' ⟶ XB := pushout.desc f jB h3.symm
  have huv : u ≫ v = f := pushout.inl_desc _ _ _
  have hu : T u := MorphismProperty.pushout_inl (P := T) jA f' hf'
  let w : pushout iA fL ⟶ pushout jA f' :=
    pushout.desc (kA ≫ u) (lB ≫ pushout.inr jA f') (by
      rw [← Category.assoc, ← sqA.w, Category.assoc, pushout.condition, ← Category.assoc, ← h1,
        Category.assoc])
  -- outer square `L_A → X'_B`, `L_A → A_t` is a pushout
  have outer : IsPushout (lA ≫ f') iA (pushout.inr jA f') (kA ≫ u) :=
    sqA.paste_horiz (IsPushout.of_hasPushout jA f').flip
  have outer' : IsPushout (fL ≫ lB) iA (pushout.inr jA f') (pushout.inl iA fL ≫ w) := by
    rw [h1, pushout.inl_desc]; exact outer
  have S1 : IsPushout lB (pushout.inr iA fL) (pushout.inr jA f') w :=
    IsPushout.of_left outer' (pushout.inr_desc _ _ _).symm (IsPushout.of_hasPushout iA fL).flip
  have sB : IsPushout (pushout.inr iA fL ≫ pushout.desc ft iB h2) lB kB
      (pushout.inr jA f' ≫ v) := by
    rw [pushout.inr_desc, pushout.inr_desc]; exact sqB.flip
  have hp : pushout.desc ft iB h2 ≫ kB = w ≫ v := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, h4, Category.assoc, huv]
    · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
        sqB.w]
  have S2 : IsPushout (pushout.desc ft iB h2) w kB v := IsPushout.of_left sB hp S1.flip
  have hv : T v := MorphismProperty.IsStableUnderCobaseChange.of_isPushout S2.flip hlam
  rw [← huv]
  exact T.comp_mem _ _ hu hv

end Step

/-! ### Colimits over subsets of a poset -/

variable {P : Type} [PartialOrder P]

/-- The subposet on `D`. -/
abbrev Sub (D : Set P) := {p : P // p ∈ D}

/-- Its inclusion. -/
abbrev subι (D : Set P) : Sub D ⥤ P where
  obj p := p.1
  map g := homOfLE (leOfHom g)

/-- `A` restricted to `D`. -/
abbrev restr (D : Set P) (A : P ⥤ PtSSet.{u}) : Sub D ⥤ PtSSet.{u} := subι D ⋙ A

/-- `colim_D A`. -/
noncomputable abbrev colD (D : Set P) (A : P ⥤ PtSSet.{u}) : PtSSet.{u} := colimit (restr D A)

/-- The colimit leg at `p ∈ D`. -/
noncomputable def ιD (D : Set P) (A : P ⥤ PtSSet.{u}) (p : P) (hp : p ∈ D) :
    A.obj p ⟶ colD D A :=
  colimit.ι (restr D A) ⟨p, hp⟩

variable (A B : P ⥤ PtSSet.{u})

lemma map_comp_le {a b c : P} (h1 : a ≤ b) (h2 : b ≤ c) :
    A.map (homOfLE h1) ≫ A.map (homOfLE h2) = A.map (homOfLE (h1.trans h2)) := by
  rw [← A.map_comp]; rfl

lemma map_le_refl (a : P) (h : a ≤ a) : A.map (homOfLE h) = 𝟙 _ := by
  rw [← A.map_id]; rfl

@[reassoc]
lemma ιD_w (D : Set P) {p q : P} (hp : p ∈ D) (hq : q ∈ D) (h : p ≤ q) :
    A.map (homOfLE h) ≫ ιD D A q hq = ιD D A p hp :=
  colimit.w (restr D A) (homOfLE h : (⟨p, hp⟩ : Sub D) ⟶ ⟨q, hq⟩)

lemma colD_hom_ext (D : Set P) {Z : PtSSet.{u}} {g h : colD D A ⟶ Z}
    (w : ∀ p hp, ιD D A p hp ≫ g = ιD D A p hp ≫ h) : g = h :=
  colimit.hom_ext fun p => w p.1 p.2

/-- The comparison `colim_D A → colim_E A` for `D ⊆ E`. -/
noncomputable def colMap {D E : Set P} (hDE : D ⊆ E) : colD D A ⟶ colD E A :=
  colimit.desc (restr D A)
    { pt := colD E A
      ι := { app := fun p => ιD E A p.1 (hDE p.2)
             naturality := fun p q g => by
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               exact ιD_w A E (hDE p.2) (hDE q.2) (leOfHom g) } }

@[reassoc (attr := simp)]
lemma ιD_colMap {D E : Set P} (hDE : D ⊆ E) (p : P) (hp : p ∈ D) :
    ιD D A p hp ≫ colMap A hDE = ιD E A p (hDE hp) :=
  colimit.ι_desc _ _

variable {A B}

/-- `colim_D f`. -/
noncomputable def colF (D : Set P) (f : A ⟶ B) : colD D A ⟶ colD D B :=
  colim.map (Functor.whiskerLeft (subι D) f)

@[reassoc (attr := simp)]
lemma ιD_colF (D : Set P) (f : A ⟶ B) (p : P) (hp : p ∈ D) :
    ιD D A p hp ≫ colF D f = f.app p ≫ ιD D B p hp :=
  ι_colimMap _ _

lemma colMap_colF {D E : Set P} (hDE : D ⊆ E) (f : A ⟶ B) :
    colMap A hDE ≫ colF E f = colF D f ≫ colMap B hDE :=
  colD_hom_ext A D fun p hp => by simp

/-- The elements strictly below `t`. -/
def below (t : P) : Set P := {q | q < t}

variable (A)

/-- The local latching map `colim_{<t} A → A(t)`. -/
noncomputable def latchP (t : P) : colD (below t) A ⟶ A.obj t :=
  colimit.desc (restr (below t) A)
    { pt := A.obj t
      ι := { app := fun q => A.map (homOfLE (le_of_lt q.2))
             naturality := fun p q g => by
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               exact map_comp_le A (leOfHom g) (le_of_lt q.2) } }

@[reassoc (attr := simp)]
lemma ιD_latchP (t q : P) (hq : q ∈ below t) :
    ιD (below t) A q hq ≫ latchP A t = A.map (homOfLE (le_of_lt hq)) :=
  colimit.ι_desc _ _

variable {A}

lemma latchP_nat (t : P) (f : A ⟶ B) :
    latchP A t ≫ f.app t = colF (below t) f ≫ latchP B t :=
  colD_hom_ext A _ fun q hq => by
    rw [ιD_latchP_assoc, ιD_colF_assoc, ιD_latchP]
    exact f.naturality _

/-- The local relative latching map `A(t) ⨿_{L_t A} L_t B → B(t)`. -/
noncomputable def relLatchP (t : P) (f : A ⟶ B) :
    pushout (latchP A t) (colF (below t) f) ⟶ B.obj t :=
  pushout.desc (f.app t) (latchP B t) (latchP_nat t f)

/-! ### The cell-attachment pushout -/

section Pushout

variable (A)

open Classical in
/-- The descended map out of `colim_D A` for the cell-attachment square. -/
noncomputable def stepDesc {D D' : Set P} {t : P}
    (hcov : ∀ q ∈ D, q ≠ t → q ∈ D') (hbelow : below t ⊆ D') (hmax : ∀ q ∈ D, t ≤ q → q = t)
    (s : PushoutCocone (colMap A hbelow) (latchP A t)) :
    colD D A ⟶ s.pt :=
  colimit.desc (restr D A)
    { pt := s.pt
      ι := { app := fun q => if h : q.1 = t then A.map (homOfLE h.le) ≫ s.inr
                else ιD D' A q.1 (hcov q.1 q.2 h) ≫ s.inl
             naturality := by
               intro q q' g
               have hle : q.1 ≤ q'.1 := leOfHom g
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               change A.map (homOfLE hle) ≫ _ = _
               by_cases h' : q'.1 = t
               · by_cases h : q.1 = t
                 · rw [dite_eq_left h', dite_eq_left h, ← Category.assoc, map_comp_le]
                 · rw [dite_eq_left h', dite_eq_right h, ← Category.assoc, map_comp_le]
                   have hlt : q.1 ∈ below t := lt_of_le_of_ne (h' ▸ hle) h
                   have e1 := ιD_colMap A hbelow q.1 hlt
                   rw [← e1, Category.assoc, s.condition, ← Category.assoc, ιD_latchP]
               · have h : q.1 ≠ t := fun h => h' (hmax q'.1 q'.2 (h ▸ hle))
                 rw [dite_eq_right h', dite_eq_right h, ← Category.assoc, ιD_w A D' _ _ hle] } }

open Classical in
lemma ιD_stepDesc {D D' : Set P} {t : P}
    (hcov : ∀ q ∈ D, q ≠ t → q ∈ D') (hbelow : below t ⊆ D') (hmax : ∀ q ∈ D, t ≤ q → q = t)
    (s : PushoutCocone (colMap A hbelow) (latchP A t)) (p : P) (hp : p ∈ D) :
    ιD D A p hp ≫ stepDesc A hcov hbelow hmax s =
      if h : p = t then A.map (homOfLE h.le) ≫ s.inr
      else ιD D' A p (hcov p hp h) ≫ s.inl :=
  colimit.ι_desc _ _

lemma step_comm {D D' : Set P} {t : P} (htD : t ∈ D) (hD'D : D' ⊆ D)
    (hbelow : below t ⊆ D') :
    colMap A hbelow ≫ colMap A hD'D = latchP A t ≫ ιD D A t htD :=
  colD_hom_ext A _ fun q hq => by
    rw [ιD_colMap_assoc, ιD_colMap, ιD_latchP_assoc, ιD_w]

/-- The cell-attachment square is a pushout. -/
theorem isPushout_step {D D' : Set P} {t : P} (htD : t ∈ D) (hD'D : D' ⊆ D) (htD' : t ∉ D')
    (hcov : ∀ q ∈ D, q ≠ t → q ∈ D') (hbelow : below t ⊆ D') (hmax : ∀ q ∈ D, t ≤ q → q = t) :
    IsPushout (colMap A hbelow) (latchP A t) (colMap A hD'D) (ιD D A t htD) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (step_comm A htD hD'D hbelow)
    (fun s => stepDesc A hcov hbelow hmax s) ?_ ?_ ?_)
  · intro s
    apply colD_hom_ext A D'
    intro p hp
    have hpt : p ≠ t := fun e => htD' (e ▸ hp)
    rw [ιD_colMap_assoc, ιD_stepDesc, dite_eq_right hpt]
  · intro s
    rw [ιD_stepDesc, dite_eq_left rfl, map_le_refl, Category.id_comp]
  · intro s m h1 h2
    apply colD_hom_ext A D
    intro p hp
    rw [ιD_stepDesc]
    by_cases hpt : p = t
    · subst hpt
      rw [dite_eq_left rfl, map_le_refl, Category.id_comp]
      exact h2
    · rw [dite_eq_right hpt, ← h1, ← ιD_colMap_assoc A hD'D]

end Pushout

/-! ### Induction over finite down-closed sets -/

section Induction

variable (T : MorphismProperty PtSSet.{u}) [T.IsStableUnderCobaseChange]
  [T.IsStableUnderComposition] [T.RespectsIso]

/-- One attachment step for the relative map. -/
theorem colF_step {D D' : Set P} {t : P} (htD : t ∈ D) (hD'D : D' ⊆ D) (htD' : t ∉ D')
    (hcov : ∀ q ∈ D, q ≠ t → q ∈ D') (hbelow : below t ⊆ D') (hmax : ∀ q ∈ D, t ≤ q → q = t)
    (f : A ⟶ B) (hf' : T (colF D' f)) (hlam : T (relLatchP t f)) : T (colF D f) :=
  relCell_step T (isPushout_step A htD hD'D htD' hcov hbelow hmax)
    (isPushout_step B htD hD'D htD' hcov hbelow hmax) (colF (below t) f) (colF D' f) (f.app t)
    (colF D f) (colMap_colF hbelow f).symm (latchP_nat t f) (colMap_colF hD'D f).symm
    (ιD_colF D f t htD).symm hf' hlam

/-- The empty colimit map is an isomorphism. -/
instance isIso_colF_empty (f : A ⟶ B) : IsIso (colF (∅ : Set P) f) := by
  have : IsEmpty (Sub (∅ : Set P)) := ⟨fun p => p.2⟩
  refine ⟨⟨colimit.desc _ ⟨_, fun p => (IsEmpty.false p).elim, fun p => (IsEmpty.false p).elim⟩,
    colimit.hom_ext fun p => (IsEmpty.false p).elim,
    colimit.hom_ext fun p => (IsEmpty.false p).elim⟩⟩

/-- **Relative cell filtration.** If every relative latching map of `f` over a finite
down-closed set `D` lies in `T`, then `colim_D f ∈ T`. -/
theorem colF_mem [DecidableEq P] (hT : ∀ {X Y : PtSSet.{u}} (g : X ⟶ Y), IsIso g → T g)
    (f : A ⟶ B) : ∀ (D : Finset P), (∀ q ∈ D, ∀ r, r ≤ q → r ∈ D) →
      (∀ t ∈ D, T (relLatchP t f)) → T (colF (↑D : Set P) f) := by
  intro D
  induction D using Finset.strongInduction
  rename_i D ih
  intro hdown hlam
  · 
    rcases D.eq_empty_or_nonempty with rfl | hne
    · have : IsIso (colF (↑(∅ : Finset P) : Set P) f) := by
        rw [Finset.coe_empty]; infer_instance
      exact hT _ this
    obtain ⟨t, htD, htmax⟩ := Finset.exists_maximal hne
    have hmax : ∀ q ∈ (↑D : Set P), t ≤ q → q = t := fun q hq htq =>
      le_antisymm (htmax hq htq) htq
    have hsub : D.erase t ⊂ D := Finset.erase_ssubset htD
    have hdown' : ∀ q ∈ D.erase t, ∀ r, r ≤ q → r ∈ D.erase t := by
      intro q hq r hrq
      rw [Finset.mem_erase] at hq ⊢
      refine ⟨fun e => hq.1 ?_, hdown q hq.2 r hrq⟩
      subst e
      exact hmax q hq.2 hrq
    have ih' := ih (D.erase t) hsub hdown' (fun t' ht' => hlam t' (Finset.mem_of_mem_erase ht'))
    refine colF_step T (A := A) (B := B) (D' := ↑(D.erase t)) htD ?_ ?_ ?_ ?_ ?_ f ih'
      (hlam t htD)
    · intro q hq; exact Finset.mem_of_mem_erase hq
    · intro h; simp at h
    · intro q hq hqt; exact Finset.mem_erase.mpr ⟨hqt, hq⟩
    · intro q hq
      exact Finset.mem_erase.mpr ⟨ne_of_lt hq, hdown t htD q (le_of_lt hq)⟩
    · exact hmax

end Induction

end StableAdams.SectionedFibrationClassification.BFGamma
