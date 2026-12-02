module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Basic
public import StableAdams.CategoryTheory.Monoidal.Permutative.ShuffleArrow
public import Mathlib.Data.Finset.Sort
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Shuffle
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The ordered-tensor section of May's restriction functor

For a linearly ordered pointed finite set `(A, a₀)` and a family `x` of objects indexed by the
non-basepoints, `J x` is the object of May's category with `(J x)_S = ⊗_{s ∈ S \ {a₀}} x_s`
(increasing order) and with comparisons the shuffles `⊗_{S ∪ T} → (⊗_S) ⊗ (⊗_T)`. Its May
axioms are instances of shuffle coherence.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

open RigidSubset Shuffle PermCat

universe u w

variable {P : PermCat.{u}} {A : Type w} [DecidableEq A] [LinearOrder A] {a₀ : A}

/-- The non-basepoints of a pointed subset, in increasing order. -/
def ordList (S : RigidSubset A a₀) : List {s : A // s ≠ a₀} :=
  (S.carrier.subtype (· ≠ a₀)).sort (· ≤ ·)

lemma ordList_nodup (S : RigidSubset A a₀) : (ordList S).Nodup := Finset.sort_nodup _ _

lemma mem_ordList {S : RigidSubset A a₀} {s : {s : A // s ≠ a₀}} :
    s ∈ ordList S ↔ (s : A) ∈ S.carrier := by
  simp [ordList]

lemma ordList_bot : ordList (⊥ : RigidSubset A a₀) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [mem_ordList, bot_carrier, Finset.mem_singleton] at hs
  exact s.2 hs

lemma ordList_eq_of_eq {S T : RigidSubset A a₀} (h : S = T) : ordList S = ordList T := by rw [h]

lemma ordList_sup_perm {S T : RigidSubset A a₀} (h : Disj S T) :
    (ordList (S ⊔ T)).Perm (ordList S ++ ordList T) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (ordList_nodup _)
  · refine List.Nodup.append (ordList_nodup _) (ordList_nodup _) ?_
    intro s hS hT
    exact s.2 (disj_iff.1 h s (mem_ordList.1 hS) (mem_ordList.1 hT))
  · ext s
    simp only [List.mem_toFinset, List.mem_append, mem_ordList, sup_carrier, Finset.mem_union]

/-- A chosen in-range shuffle word from `ordList (S ⊔ T)` to `ordList S ++ ordList T`. -/
noncomputable def cmpWord (S T : RigidSubset A a₀) (h : Disj S T) : List ℕ :=
  Classical.choose (exists_word_of_perm (ordList_sup_perm h))

lemma cmpWord_inRange (S T : RigidSubset A a₀) (h : Disj S T) :
    InRange (ordList (S ⊔ T)).length (cmpWord S T h) :=
  (Classical.choose_spec (exists_word_of_perm (ordList_sup_perm h))).1

lemma act_cmpWord (S T : RigidSubset A a₀) (h : Disj S T) :
    act (cmpWord S T h) (ordList (S ⊔ T)) = ordList S ++ ordList T :=
  (Classical.choose_spec (exists_word_of_perm (ordList_sup_perm h))).2

variable (x : {s : A // s ≠ a₀} → P.Obj)

lemma wordVal_eq_ident_of_nodup {ι : Type*} (y : ι → P.Obj) {l : List ι} (hl : l.Nodup)
    {w : List ℕ} (h : act w l = l) : wordVal y w l = P.ident (tensorFam y l) :=
  wordVal_eq_of_nodup y hl (w' := []) h

lemma comp_wordVal {ι : Type*} (y : ι → P.Obj) (u v : List ℕ) (l : List ι) (h) :
    P.comp (wordVal y u l) (wordVal y v (act u l)) h = wordVal y (u ++ v) l :=
  (wordVal_append y u v l).symm

/-- The comparison arrow of the ordered-tensor object. -/
noncomputable def sectionCmp (S T : RigidSubset A a₀) (h : Disj S T) :
    (tensorFam x (ordList (S ⊔ T)) : P.Obj) ⟶ tensorFam x (ordList S) ⊗ tensorFam x (ordList T) :=
  ⟨wordVal x (cmpWord S T h) (ordList (S ⊔ T)), src_wordVal _ _ _,
    by rw [tgt_wordVal, act_cmpWord, tensorFam_append]; rfl⟩

lemma sectionCmp_val (S T : RigidSubset A a₀) (h : Disj S T) :
    ((sectionCmp x S T h : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      wordVal x (cmpWord S T h) (ordList (S ⊔ T)) := rfl

/-- The ordered-tensor object `J x` of May's category. -/
noncomputable def sectionObj : MayObj P A a₀ where
  ob S := tensorFam x (ordList S)
  ob_bot := by rw [ordList_bot]; rfl
  cmp S T h := sectionCmp x S T h
  isIso_cmp S T h := by
    refine ⟨⟨⟨wordVal x (cmpWord S T h).reverse (ordList S ++ ordList T), ?_, ?_⟩, ?_, ?_⟩⟩
    · rw [src_wordVal, tensorFam_append]; rfl
    · rw [tgt_wordVal, ← act_cmpWord S T h, act_reverse_act]
    · apply ArrowCat.hom_ext
      change P.comp (wordVal x (cmpWord S T h) (ordList (S ⊔ T)))
        (wordVal x (cmpWord S T h).reverse (ordList S ++ ordList T)) _ = P.ident _
      refine (ArrowCat.comp_congr P.toArrowCat rfl
        (congrArg (wordVal x (cmpWord S T h).reverse) (act_cmpWord S T h).symm) _).trans ?_
      refine (comp_wordVal x _ _ _ _).trans (wordVal_eq_ident_of_nodup x (ordList_nodup _) ?_)
      rw [act_append, act_reverse_act]
    · apply ArrowCat.hom_ext
      have hnd : (ordList S ++ ordList T).Nodup := (ordList_sup_perm h).nodup_iff.1 (ordList_nodup _)
      change P.comp (wordVal x (cmpWord S T h).reverse (ordList S ++ ordList T))
        (wordVal x (cmpWord S T h) (ordList (S ⊔ T))) _ = P.ident _
      have e : ordList (S ⊔ T) = act (cmpWord S T h).reverse (ordList S ++ ordList T) := by
        rw [← act_cmpWord S T h, act_reverse_act]
      refine (ArrowCat.comp_congr P.toArrowCat rfl (congrArg (wordVal x (cmpWord S T h)) e) _).trans ?_
      refine (comp_wordVal x _ _ _ _).trans ((wordVal_eq_ident_of_nodup x hnd ?_).trans ?_)
      · rw [act_append, ← e, act_cmpWord]
      · rw [tensorFam_append]; rfl
  cmp_bot_left T h := by
    apply ArrowCat.hom_ext
    rw [sectionCmp_val, ArrowCat.eqToHom_val,
      wordVal_eq_ident_of_nodup x (ordList_nodup _)]
    rw [act_cmpWord, ordList_bot, List.nil_append, bot_sup]
  cmp_bot_right S h := by
    apply ArrowCat.hom_ext
    rw [sectionCmp_val, ArrowCat.eqToHom_val,
      wordVal_eq_ident_of_nodup x (ordList_nodup _)]
    rw [act_cmpWord, ordList_bot, List.append_nil, sup_bot]
  cmp_assoc R S T hRS hST h₁ h₂ := by
    apply ArrowCat.hom_ext
    have hL : ordList (R ⊔ (S ⊔ T)) = ordList (R ⊔ S ⊔ T) := ordList_eq_of_eq (sup_assoc R S T).symm
    have e1 : act (cmpWord (R ⊔ S) T h₁) (ordList (R ⊔ S ⊔ T)) = ordList (R ⊔ S) ++ ordList T :=
      act_cmpWord _ _ _
    have e3 : act (cmpWord R (S ⊔ T) h₂) (ordList (R ⊔ (S ⊔ T))) = ordList R ++ ordList (S ⊔ T) :=
      act_cmpWord _ _ _
    have lhs : P.comp (wordVal x (cmpWord (R ⊔ S) T h₁) (ordList (R ⊔ S ⊔ T)))
        (P.tensorMor (wordVal x (cmpWord R S hRS) (ordList (R ⊔ S))) (P.ident (tensorFam x (ordList T))))
        (by rw [P.src_tensor, src_wordVal, P.src_ident, tgt_wordVal, e1, tensorFam_append]) =
        wordVal x (cmpWord (R ⊔ S) T h₁ ++ cmpWord R S hRS) (ordList (R ⊔ S ⊔ T)) := by
      refine (ArrowCat.comp_congr P.toArrowCat rfl
        (g' := wordVal x (cmpWord R S hRS) (act (cmpWord (R ⊔ S) T h₁) (ordList (R ⊔ S ⊔ T)))) ?_ _).trans
        (comp_wordVal x _ _ _ _)
      rw [e1, wordVal_append_of_inRange x _ _ _ (cmpWord_inRange _ _ _)]
    have rhs : P.comp (wordVal x (cmpWord R (S ⊔ T) h₂) (ordList (R ⊔ (S ⊔ T))))
        (P.tensorMor (P.ident (tensorFam x (ordList R))) (wordVal x (cmpWord S T hST) (ordList (S ⊔ T))))
        (by rw [P.src_tensor, src_wordVal, P.src_ident, tgt_wordVal, e3, tensorFam_append]) =
        wordVal x (cmpWord R (S ⊔ T) h₂ ++ (cmpWord S T hST).map (· + (ordList R).length))
          (ordList (R ⊔ (S ⊔ T))) := by
      refine (ArrowCat.comp_congr P.toArrowCat rfl
        (g' := wordVal x ((cmpWord S T hST).map (· + (ordList R).length))
          (act (cmpWord R (S ⊔ T) h₂) (ordList (R ⊔ (S ⊔ T))))) ?_ _).trans
        (comp_wordVal x _ _ _ _)
      rw [e3, wordVal_shift]
    have mid : wordVal x (cmpWord (R ⊔ S) T h₁ ++ cmpWord R S hRS) (ordList (R ⊔ S ⊔ T)) =
        wordVal x (cmpWord R (S ⊔ T) h₂ ++ (cmpWord S T hST).map (· + (ordList R).length))
          (ordList (R ⊔ (S ⊔ T))) := by
      rw [hL]
      refine wordVal_eq_of_nodup x (ordList_nodup _) ?_
      rw [act_append, act_append, e1, act_append_of_inRange _ _ _ (cmpWord_inRange _ _ _),
        act_cmpWord, ← hL, e3, act_shift_append, act_cmpWord, List.append_assoc]
    refine lhs.trans (mid.trans (rhs.symm.trans ?_))
    refine Eq.trans ?_ (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).symm
    refine Eq.trans ?_ (ArrowCat.ident_comp' P.toArrowCat _ _ _).symm
    exact ArrowCat.comp_congr P.toArrowCat rfl (ArrowCat.comp_ident' P.toArrowCat _ _ _).symm _
  cmp_sym S T h h' := by
    apply ArrowCat.hom_ext
    obtain ⟨wb, hwb, hvb⟩ := exists_wordVal_eq_sym x (ordList S) (ordList T)
    have hL : ordList (T ⊔ S) = ordList (S ⊔ T) := ordList_eq_of_eq (sup_comm T S)
    have e1 := act_cmpWord S T h
    have lhs : P.comp (wordVal x (cmpWord S T h) (ordList (S ⊔ T)))
        (P.sym (tensorFam x (ordList S)) (tensorFam x (ordList T)))
        (by rw [tgt_wordVal, e1, P.src_sym, tensorFam_append]) =
        wordVal x (cmpWord S T h ++ wb) (ordList (S ⊔ T)) := by
      refine (ArrowCat.comp_congr P.toArrowCat rfl
        (g' := wordVal x wb (act (cmpWord S T h) (ordList (S ⊔ T)))) ?_ _).trans
        (comp_wordVal x _ _ _ _)
      rw [e1, hvb]
    refine lhs.trans (Eq.trans ?_ (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).symm)
    refine Eq.trans ?_ (ArrowCat.ident_comp' P.toArrowCat _ _ _).symm
    change _ = wordVal x (cmpWord T S h') (ordList (T ⊔ S))
    rw [hL]
    refine wordVal_eq_of_nodup x (ordList_nodup _) ?_
    rw [act_append, e1, hwb, ← hL, act_cmpWord]

/-! ### The section on arrows -/

section MapVal

variable {ι : Type*} {y z : ι → P.Obj}

/-- The arrow underlying the ordered tensor of a family of arrows. -/
def mapVal (φ : ∀ k, y k ⟶ z k) (l : List ι) : P.Mor :=
  ((mapFam φ l : _ ⟶ _) : ArrowCat.Hom _ _ _).val

lemma mapVal_nil (φ : ∀ k, y k ⟶ z k) : mapVal φ [] = P.ident P.unit := rfl

lemma mapVal_cons (φ : ∀ k, y k ⟶ z k) (k : ι) (l : List ι) :
    mapVal φ (k :: l) = P.tensorMor ((φ k : _ ⟶ _) : ArrowCat.Hom _ _ _).val (mapVal φ l) := rfl

lemma mapVal_append (φ : ∀ k, y k ⟶ z k) : ∀ l m : List ι,
    mapVal φ (l ++ m) = P.tensorMor (mapVal φ l) (mapVal φ m)
  | [], m => (P.unit_tensorMor _).symm
  | k :: l, m => by
    rw [List.cons_append, mapVal_cons, mapVal_append φ l m, mapVal_cons, P.tensorMor_assoc]

lemma mapFam_id : ∀ l : List ι, mapFam (fun k => 𝟙 (y k)) l = 𝟙 _
  | [] => rfl
  | k :: l => by
    change (𝟙 (y k)) ⊗ₘ mapFam (fun k => 𝟙 (y k)) l = _
    rw [mapFam_id l, MonoidalCategory.id_tensorHom_id]

lemma mapFam_comp {w : ι → P.Obj} (φ : ∀ k, y k ⟶ z k) (ψ : ∀ k, z k ⟶ w k) : ∀ l : List ι,
    mapFam (fun k => φ k ≫ ψ k) l = mapFam φ l ≫ mapFam ψ l
  | [] => (Category.comp_id _).symm
  | k :: l => by
    change (φ k ≫ ψ k) ⊗ₘ mapFam (fun k => φ k ≫ ψ k) l = (φ k ⊗ₘ mapFam φ l) ≫ (ψ k ⊗ₘ mapFam ψ l)
    rw [mapFam_comp φ ψ l, MonoidalCategory.tensorHom_comp_tensorHom]

lemma comp_mapVal_wordVal (φ : ∀ k, y k ⟶ z k) (w : List ℕ) (l : List ι) (h h') :
    P.comp (mapVal φ l) (wordVal z w l) h = P.comp (wordVal y w l) (mapVal φ (act w l)) h' :=
  congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (mapFam_comp_wordFam φ w l)

end MapVal

variable {x}

/-- The section `J` on arrows. -/
noncomputable def sectionHom {y : {s : A // s ≠ a₀} → P.Obj} (φ : ∀ s, x s ⟶ y s) :
    sectionObj x ⟶ sectionObj y where
  app S := mapFam φ (ordList S)
  app_bot := by
    apply ArrowCat.hom_ext
    rw [ArrowCat.eqToHom_val]
    change mapVal φ (ordList ⊥) = _
    have : ∀ l : List {s : A // s ≠ a₀}, l = [] → mapVal φ l = P.ident (tensorFam x l) := by
      rintro l rfl; rfl
    exact this _ ordList_bot
  naturality S T h := by
    apply ArrowCat.hom_ext
    change P.comp (wordVal x (cmpWord S T h) (ordList (S ⊔ T)))
      (P.tensorMor (mapVal φ (ordList S)) (mapVal φ (ordList T))) _ =
      P.comp (mapVal φ (ordList (S ⊔ T))) (wordVal y (cmpWord S T h) (ordList (S ⊔ T))) _
    exact (ArrowCat.comp_congr P.toArrowCat rfl (by rw [act_cmpWord, mapVal_append]) _).trans
      (comp_mapVal_wordVal φ _ _ _ _).symm

variable (P A a₀) in
/-- The ordered-tensor section `J : 𝒜^{A \ a₀} ⥤ 𝒜(A)`. -/
noncomputable def maySection : ({s : A // s ≠ a₀} → P.Obj) ⥤ MayObj P A a₀ where
  obj := sectionObj
  map φ := sectionHom φ
  map_id x := MayObj.hom_ext fun S => mapFam_id _
  map_comp φ ψ := MayObj.hom_ext fun S => mapFam_comp φ ψ _

/-! ### The restriction functor and `PJ = 1` -/

/-- The pointed singleton `{a₀, s}`. -/
def single (s : {s : A // s ≠ a₀}) : RigidSubset A a₀ :=
  ⟨{a₀, (s : A)}, Finset.mem_insert_self _ _⟩

lemma ordList_single (s : {s : A // s ≠ a₀}) : ordList (single s) = [s] := by
  have : (single s).carrier.subtype (· ≠ a₀) = {s} := by
    ext t
    simp only [single, Finset.mem_subtype, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact absurd h t.2
      · exact Subtype.ext h
    · rintro rfl; exact Or.inr rfl
  rw [ordList, this, Finset.sort_singleton]

variable (P A a₀) in
/-- May's restriction `P : 𝒜(A) ⥤ 𝒜^{A \ a₀}` to singleton objects and arrows. -/
def restriction : MayObj P A a₀ ⥤ ({s : A // s ≠ a₀} → P.Obj) where
  obj a s := a.ob (single s)
  map f s := (f : MayObj.Hom _ _).app (single s)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma sectionObj_ob_single (s : {s : A // s ≠ a₀}) :
    (sectionObj x).ob (single s) = x s := by
  change (tensorFam x (ordList (single s)) : P.Ob) = x s
  rw [ordList_single]; exact tensorFam_singleton x s

/-- `PJ = 1`: restricting the ordered-tensor section recovers the family. -/
theorem maySection_comp_restriction :
    maySection P A a₀ ⋙ restriction P A a₀ = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => funext fun s => sectionObj_ob_single (x := x) s)
    (fun x y φ => funext fun s => ArrowCat.hom_ext ?_)
  simp only [Functor.comp_map, Functor.id_map, Pi.comp_apply, CategoryTheory.Functor.eqToHom_proj]
  change mapVal φ (ordList (single s)) = _
  have : ∀ l : List {s : A // s ≠ a₀}, l = [s] →
      mapVal φ l = ((φ s : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
    rintro l rfl; exact P.tensorMor_unit _
  rw [this _ (ordList_single s), ArrowCat.eqToHom_comp_comp_eqToHom_val]

/-! ### The comparison shuffle is `σ_c` of the two-block collapse -/

section TwoBlock

open GammaSpaceHomotopyTheory

variable {n : ℕ}

/-- The collapse `{0, …, n} → {0, 1, 2}` of two pointed subsets: `S ∖ 0 ↦ 1`, `T ∖ S ↦ 2`, the rest
to the basepoint. -/
def twoBlock (S T : RigidSubset (Fin (n + 1)) 0) (u : Fin (n + 1)) : Fin 3 :=
  if u = 0 then 0 else if u ∈ S.carrier then 1 else if u ∈ T.carrier then 2 else 0

lemma mem_pre_twoBlock {S T : RigidSubset (Fin (n + 1)) 0} {u : Fin (n + 1)} :
    u ∈ FinPt.pre (twoBlock S T) {1, 2} ↔ u ≠ 0 ∧ (u ∈ S.carrier ∨ u ∈ T.carrier) := by
  rw [FinPt.mem_pre, twoBlock]
  by_cases h0 : u = 0
  · simp [h0]
  · by_cases hS : u ∈ S.carrier <;> by_cases hT : u ∈ T.carrier <;> simp [h0, hS, hT]

/-- **`cmpWord` lists `S ⊔ T` by `σ_c`**: for disjoint pointed `S, T ⊆ {0, …, n}` the target
`ordList S ++ ordList T` of the comparison word `cmpWord S T h` is the nonbase part of `S ⊔ T`
listed by the permutation `FinPt.fibreSort` of the collapse `twoBlock S T` at `{1, 2}`. -/
theorem act_cmpWord_eq_fibreSort (S T : RigidSubset (Fin (n + 1)) 0) (h : Disj S T) :
    (act (cmpWord S T h) (ordList (S ⊔ T))).map Subtype.val =
      List.ofFn fun i => (FinPt.pre (twoBlock S T) {1, 2}).orderEmbOfFin rfl
        ((FinPt.fibreSort (twoBlock S T) {1, 2}).symm i) := by
  rw [act_cmpWord]
  set c := twoBlock S T
  have hcS : ∀ x : {s : Fin (n + 1) // s ≠ 0}, x ∈ ordList S → c x = 1 := fun x hx => by
    simp [c, twoBlock, x.2, mem_ordList.1 hx]
  have hcT : ∀ x : {s : Fin (n + 1) // s ≠ 0}, x ∈ ordList T → c x = 2 := fun x hx => by
    have hS : (x : Fin (n + 1)) ∉ S.carrier := fun hS => x.2 (disj_iff.1 h _ hS (mem_ordList.1 hx))
    simp [c, twoBlock, x.2, hS, mem_ordList.1 hx]
  have hsort : ∀ U : RigidSubset (Fin (n + 1)) 0, (ordList U).Pairwise (· < ·) := fun U =>
    ((Finset.pairwise_sort _ _).and (ordList_nodup U)).imp fun h => lt_of_le_of_ne h.1 h.2
  refine List.Perm.eq_of_pairwise
    (le := fun u v => toLex ((c u : ℕ), u) < toLex ((c v : ℕ), v))
    (fun a b _ _ h1 h2 => absurd h2 (lt_asymm h1)) ?_ ?_ ?_
  · rw [List.pairwise_map, List.pairwise_append]
    refine ⟨(hsort S).imp_of_mem fun {x y} hx hy hxy => ?_,
      (hsort T).imp_of_mem fun {x y} hx hy hxy => ?_, fun x hx y hy => ?_⟩
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hcS x hx, hcS y hy], hxy⟩)
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hcT x hx, hcT y hy], hxy⟩)
    · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
      rw [hcS x hx, hcT y hy]
      show ((1 : Fin 3) : ℕ) < ((2 : Fin 3) : ℕ)
      decide
  · refine List.pairwise_ofFn.2 fun i j hij => ?_
    exact (FinPt.fibreSort_lt_fibreSort_iff c {1, 2} ((FinPt.fibreSort c {1, 2}).symm i)
      ((FinPt.fibreSort c {1, 2}).symm j)).1 (by simpa using hij)
  · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
    · exact ((ordList_sup_perm h).nodup_iff.1 (ordList_nodup _)).map Subtype.val_injective
    · exact List.nodup_ofFn.2
        (((FinPt.pre c {1, 2}).orderEmbOfFin rfl).injective.comp (Equiv.injective _))
    · simp only [List.mem_map, List.mem_append, List.mem_ofFn, mem_ordList]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hu : (t : Fin (n + 1)) ∈ FinPt.pre c {1, 2} := mem_pre_twoBlock.2 ⟨t.2, ht⟩
        refine ⟨FinPt.fibreSort c {1, 2} (FinPt.rkFin _ hu), ?_⟩
        rw [Equiv.symm_apply_apply, FinPt.orderEmbOfFin_rkFin]
      · rintro ⟨i, rfl⟩
        have hu := mem_pre_twoBlock.1 (Finset.orderEmbOfFin_mem (FinPt.pre c {1, 2}) rfl
          ((FinPt.fibreSort c {1, 2}).symm i))
        exact ⟨⟨_, hu.1⟩, hu.2, rfl⟩

end TwoBlock

end StableAdams.SectionedFibrationClassification
