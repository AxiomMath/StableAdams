module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Pinched cubes: the normal flags identify the actual cube quotients

A `q`-simplex `x` of `Qⁿ` gives the chain `A_t = {coordinates equal to 1 at t}`. For the positive
quotient put `r = max (A₀ ∪ {0})` and `B_t = {r} ∪ (A_t ∩ {r + 1, …, n})`; this is invariant under the
generating relations, commutes with the operators, and every flag has a representative (coordinate
`r` fixed to one, lower coordinates zero), which is related to every simplex with the same normal
form. Hence the normal form descends to an isomorphism `Sⁿ₊ ≅` positive flags; likewise
`Sⁿ₋ ≅` negative flags with `s = min (A₀ ∪ {n})`. Both are instances of one construction over a
linear order with bottom (`[n]`, resp. `[n]` reversed) and a coordinate labelling hitting every
non-bottom vertex once.
-/

open CategoryTheory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace Pinched

universe u

open SSet

/-! ### Simplices of `I` -/

/-- The value at `t` of a simplex of `I = Δ[1]`. -/
def ival {U : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj U) (t : Fin (U.unop.len + 1)) : Fin 2 :=
  (stdSimplex.objEquiv x).toOrderHom t

lemma ival_mono {U : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj U) {t t' : Fin (U.unop.len + 1)} (h : t ≤ t')
    (hx : ival x t = 1) : ival x t' = 1 := by
  have := (stdSimplex.objEquiv x).toOrderHom.monotone h
  change ival x t ≤ ival x t' at this
  rw [hx] at this
  exact le_antisymm (by have := (ival x t').2; rw [Fin.le_def]; omega) this

lemma ival_ext {U : SimplexCategoryᵒᵖ} {x y : (Δ[1] : SSet.{u}).obj U} (h : ∀ t, ival x t = 1 ↔ ival y t = 1) :
    x = y := by
  apply stdSimplex.objEquiv.injective
  ext t : 3
  have h1 := h t
  have hx := (ival x t).2
  have hy := (ival y t).2
  change ival x t = ival y t
  rcases Fin.exists_fin_two.1 ⟨ival x t, rfl⟩ with e | e <;>
  rcases Fin.exists_fin_two.1 ⟨ival y t, rfl⟩ with e' | e' <;> simp_all

lemma isOne_iff {U : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj U) : IsOne x ↔ ival x 0 = 1 :=
  ⟨fun h => h 0, fun h k => ival_mono x (Fin.zero_le k) h⟩

/-- The simplex of `I` with prescribed monotone values. -/
def imk {U : SimplexCategoryᵒᵖ} (f : Fin (U.unop.len + 1) →o Fin 2) : (Δ[1] : SSet.{u}).obj U :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f)

lemma ival_imk {U : SimplexCategoryᵒᵖ} (f : Fin (U.unop.len + 1) →o Fin 2) (t : Fin (U.unop.len + 1)) :
    ival (imk.{u} f) t = f t := by
  simp [ival, imk]

lemma ival_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : (Δ[1] : SSet.{u}).obj U) (t : Fin (V.unop.len + 1)) :
    ival ((Δ[1] : SSet.{u}).map θ x) t = ival x (θ.unop.toOrderHom t) := rfl

/-! ### The generic normal form -/

section Generic

variable {α : Type u} [LinearOrder α] [OrderBot α] {n : ℕ} (c : Fin n → α)

/-- The generic relation: on the face where coordinate `j` is one, forget the coordinates `i` with
`c i < c j`. -/
def Rel {U : SimplexCategoryᵒᵖ} (x y : (cube.{u} n).obj U) : Prop :=
  ∃ j : Fin n, IsOne (x j) ∧ IsOne (y j) ∧ ∀ i, c j ≤ c i → x i = y i

/-- The vertices whose coordinate is one at `t`. -/
noncomputable def Aset {U : SimplexCategoryᵒᵖ} (x : (cube.{u} n).obj U) (t : Fin (U.unop.len + 1)) : Finset α := by
  classical exact (Finset.univ.filter fun i => ival (x i) t = 1).image c

lemma mem_Aset {U : SimplexCategoryᵒᵖ} (x : (cube.{u} n).obj U) (t : Fin (U.unop.len + 1)) (a : α) :
    a ∈ Aset c x t ↔ ∃ i, ival (x i) t = 1 ∧ c i = a := by
  classical
  simp [Aset]

lemma Aset_mono {U : SimplexCategoryᵒᵖ} (x : (cube.{u} n).obj U) {t t' : Fin (U.unop.len + 1)} (h : t ≤ t') :
    insert ⊥ (Aset c x t) ⊆ insert ⊥ (Aset c x t') := by
  intro a ha
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact Finset.mem_insert_self _ _
  · obtain ⟨i, hi, rfl⟩ := (mem_Aset c x t a).1 ha
    exact Finset.mem_insert_of_mem ((mem_Aset c x t' _).2 ⟨i, ival_mono _ h hi, rfl⟩)

/-- `r = max (A₀ ∪ {⊥})`. -/
noncomputable def rnf {U : SimplexCategoryᵒᵖ} (x : (cube.{u} n).obj U) : α :=
  (insert ⊥ (Aset c x 0)).max' (Finset.insert_nonempty _ _)

/-- **The normal form** `B_t = {r} ∪ (A_t ∩ {> r})`, written `{a ∈ A_t ∪ {⊥} | r ≤ a}`. -/
noncomputable def nf {U : SimplexCategoryᵒᵖ} (x : (cube.{u} n).obj U) : Flag α U.unop.len where
  B t := (insert ⊥ (Aset c x t)).filter (rnf c x ≤ ·)
  mono t t' h := Finset.filter_subset_filter _ (Aset_mono c x h)
  r := rnf c x
  B0 := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hle⟩
      exact le_antisymm (Finset.le_max' _ _ ha) hle
    · rintro rfl
      exact ⟨Finset.max'_mem _ _, le_rfl⟩
  ge t a ha := (Finset.mem_filter.1 ha).2

lemma mem_nf {U : SimplexCategoryᵒᵖ} (x : (cube.{u} n).obj U) (t : Fin (U.unop.len + 1)) (a : α) :
    a ∈ (nf c x).B t ↔ a ∈ insert ⊥ (Aset c x t) ∧ rnf c x ≤ a := Finset.mem_filter

/-- The max of a set equals the max of its part above a member. -/
lemma max'_filter_eq {S : Finset α} {b : α} (hb : b ∈ S) (hS : S.Nonempty) :
    (S.filter (b ≤ ·)).max' ⟨b, Finset.mem_filter.2 ⟨hb, le_rfl⟩⟩ = S.max' hS := by
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun a ha => Finset.le_max' _ _ (Finset.mem_filter.1 ha).1
  · exact Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.max'_mem _ _, Finset.le_max' _ _ hb⟩)

variable (hc : ∀ i, c i ≠ ⊥)
include hc

/-- **The normal form is invariant under the generating relations.** -/
lemma nf_eq_of_rel {U : SimplexCategoryᵒᵖ} {x y : (cube.{u} n).obj U} (h : Rel c x y) : nf c x = nf c y := by
  obtain ⟨j, hxj, hyj, hagree⟩ := h
  have hx0 : c j ∈ insert ⊥ (Aset c x 0) := Finset.mem_insert_of_mem ((mem_Aset c x 0 _).2 ⟨j, hxj 0, rfl⟩)
  have hy0 : c j ∈ insert ⊥ (Aset c y 0) := Finset.mem_insert_of_mem ((mem_Aset c y 0 _).2 ⟨j, hyj 0, rfl⟩)
  have key : ∀ t, (insert ⊥ (Aset c x t)).filter (c j ≤ ·) = (insert ⊥ (Aset c y t)).filter (c j ≤ ·) := by
    intro t
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert, mem_Aset]
    have hbot : ¬ c j ≤ ⊥ := fun h => hc j (le_bot_iff.1 h)
    constructor
    · rintro ⟨rfl | ⟨i, hi, rfl⟩, hle⟩
      · exact absurd hle hbot
      · exact ⟨Or.inr ⟨i, (hagree i hle) ▸ hi, rfl⟩, hle⟩
    · rintro ⟨rfl | ⟨i, hi, rfl⟩, hle⟩
      · exact absurd hle hbot
      · exact ⟨Or.inr ⟨i, (hagree i hle).symm ▸ hi, rfl⟩, hle⟩
  have hr : rnf c x = rnf c y := by
    unfold rnf
    rw [← max'_filter_eq hx0, ← max'_filter_eq hy0]
    congr 1
    exact key 0
  have hjr : c j ≤ rnf c x := Finset.le_max' _ _ hx0
  apply Flag.ext'
  funext t
  ext a
  rw [mem_nf, mem_nf, ← hr]
  constructor
  · rintro ⟨ha, hle⟩
    have : a ∈ (insert ⊥ (Aset c x t)).filter (c j ≤ ·) := Finset.mem_filter.2 ⟨ha, hjr.trans hle⟩
    rw [key t] at this
    exact ⟨(Finset.mem_filter.1 this).1, hle⟩
  · rintro ⟨ha, hle⟩
    have : a ∈ (insert ⊥ (Aset c y t)).filter (c j ≤ ·) := Finset.mem_filter.2 ⟨ha, hjr.trans hle⟩
    rw [← key t] at this
    exact ⟨(Finset.mem_filter.1 this).1, hle⟩

omit hc in
/-- **The normal form commutes with the operators.** -/
lemma nf_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : (cube.{u} n).obj U) :
    nf c ((cube.{u} n).map θ x) = (nf c x).restrict θ.unop.toOrderHom := by
  have hA : ∀ t, Aset c ((cube.{u} n).map θ x) t = Aset c x (θ.unop.toOrderHom t) := fun t => rfl
  have hsub : insert ⊥ (Aset c x 0) ⊆ insert ⊥ (Aset c x (θ.unop.toOrderHom 0)) :=
    Aset_mono c x (Fin.zero_le _)
  have hr0 : rnf c x ≤ (insert ⊥ (Aset c x (θ.unop.toOrderHom 0))).max' (Finset.insert_nonempty _ _) :=
    Finset.max'_subset _ hsub
  have hmax : ((nf c x).B (θ.unop.toOrderHom 0)).max' ((nf c x).nonempty _) =
      (insert ⊥ (Aset c x (θ.unop.toOrderHom 0))).max' (Finset.insert_nonempty _ _) := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun a ha => Finset.le_max' _ _ ((mem_nf c x _ a).1 ha).1
    · exact Finset.le_max' _ _ ((mem_nf c x _ _).2 ⟨Finset.max'_mem _ _, hr0⟩)
  have hrθ : rnf c ((cube.{u} n).map θ x) =
      (insert ⊥ (Aset c x (θ.unop.toOrderHom 0))).max' (Finset.insert_nonempty _ _) := rfl
  apply Flag.ext'
  funext t
  ext a
  rw [mem_nf, Flag.mem_restrict, mem_nf, hmax, hrθ, hA]
  constructor
  · rintro ⟨ha, hle⟩
    exact ⟨⟨ha, hr0.trans hle⟩, hle⟩
  · rintro ⟨⟨ha, -⟩, hle⟩
    exact ⟨ha, hle⟩

/-- The representative of a flag: coordinate `i` is one exactly at the parameters with `c i ∈ B_t`. -/
noncomputable def rep {U : SimplexCategoryᵒᵖ} (F : Flag α U.unop.len) : (cube.{u} n).obj U := by
  classical
  exact fun i => imk ⟨fun t => if c i ∈ F.B t then 1 else 0, fun t t' h => by
    show (if c i ∈ F.B t then (1 : Fin 2) else 0) ≤ (if c i ∈ F.B t' then 1 else 0)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (F.mono h h1) h2
    · exact Fin.zero_le _
    · exact le_rfl⟩

omit hc in
lemma ival_rep {U : SimplexCategoryᵒᵖ} (F : Flag α U.unop.len) (i : Fin n) (t : Fin (U.unop.len + 1)) :
    ival (rep c F i) t = 1 ↔ c i ∈ F.B t := by
  classical
  unfold rep
  rw [ival_imk]
  show (if c i ∈ F.B t then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h <;> simp [h]

variable (hsurj : ∀ a : α, a ≠ ⊥ → ∃ i, c i = a) (hinj : Function.Injective c)
include hsurj

omit hinj hc in
lemma Aset_rep {U : SimplexCategoryᵒᵖ} (F : Flag α U.unop.len) (t : Fin (U.unop.len + 1)) :
    insert ⊥ (Aset c (rep c F) t) = insert ⊥ (F.B t) := by
  ext a
  simp only [Finset.mem_insert, mem_Aset, ival_rep]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr hi
  · rintro (rfl | ha)
    · exact Or.inl rfl
    · by_cases hb : a = ⊥
      · exact Or.inl hb
      · obtain ⟨i, rfl⟩ := hsurj a hb
        exact Or.inr ⟨i, ha, rfl⟩

omit hinj in
/-- **Every flag is a normal form.** -/
lemma nf_rep {U : SimplexCategoryᵒᵖ} (F : Flag α U.unop.len) : nf c (rep c F) = F := by
  have hr : rnf c (rep c F) = F.r := by
    unfold rnf
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun a ha => ?_
      rw [Aset_rep c hsurj F 0] at ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact bot_le
      · rw [F.B0, Finset.mem_singleton] at ha; exact ha.le
    · refine Finset.le_max' _ _ ?_
      rw [Aset_rep c hsurj F 0]
      exact Finset.mem_insert_of_mem (F.r_mem 0)
  apply Flag.ext'
  funext t
  ext a
  rw [mem_nf, hr, Aset_rep c hsurj F t, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | ha, hle⟩
    · rw [← le_bot_iff.1 hle]; exact F.r_mem t
    · exact ha
  · intro ha
    exact ⟨Or.inr ha, F.ge t a ha⟩

include hinj in
/-- **Each simplex is related to the representative of its normal form.** -/
lemma rel_rep {U : SimplexCategoryᵒᵖ} (x : (cube.{u} n).obj U) : x = rep c (nf c x) ∨ Rel c x (rep c (nf c x)) := by
  by_cases hb : rnf c x = ⊥
  · left
    funext i
    apply ival_ext
    intro t
    rw [ival_rep, mem_nf, hb]
    simp only [bot_le, and_true, Finset.mem_insert, mem_Aset]
    constructor
    · intro h; exact Or.inr ⟨i, h, rfl⟩
    · rintro (h | ⟨i', hi', e⟩)
      · exact absurd h (hc i)
      · rwa [hinj e] at hi'
  · right
    obtain ⟨j, hj⟩ := hsurj _ hb
    have hmem : rnf c x ∈ insert ⊥ (Aset c x 0) := Finset.max'_mem _ _
    rcases Finset.mem_insert.1 hmem with h | h
    · exact absurd h hb
    obtain ⟨j', hj', hj'e⟩ := (mem_Aset c x 0 _).1 h
    refine ⟨j', (isOne_iff _).2 hj', (isOne_iff _).2 ?_, fun i hi => ?_⟩
    · rw [ival_rep, mem_nf, hj'e]
      exact ⟨hmem, le_rfl⟩
    · apply ival_ext
      intro t
      rw [ival_rep, mem_nf]
      have hle : rnf c x ≤ c i := hj'e ▸ hi
      constructor
      · intro hx
        exact ⟨Finset.mem_insert_of_mem ((mem_Aset c x t _).2 ⟨i, hx, rfl⟩), hle⟩
      · rintro ⟨hm, -⟩
        rcases Finset.mem_insert.1 hm with h' | h'
        · exact absurd h' (hc i)
        · obtain ⟨i', hi', e⟩ := (mem_Aset c x t _).1 h'
          rwa [hinj e] at hi'

/-! ### The identification -/

omit hc hsurj in
/-- The normal form as a simplicial map `Qⁿ → flags`. -/
noncomputable def nfHom : cube.{u} n ⟶ flagSSet α where
  app _ := ↾fun x => nf c x
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => nf_map c θ x

include hinj in
/-- **The normal form descends to an isomorphism from the actual quotient.** Here `R` is any
relation on `Qⁿ` equivalent to the generic one. -/
theorem isIso_quotDesc (R : ∀ {U : SimplexCategoryᵒᵖ}, (cube.{u} n).obj U → (cube.{u} n).obj U → Prop) (hR)
    (hRc : ∀ {U : SimplexCategoryᵒᵖ} (x y : (cube.{u} n).obj U), R x y ↔ Rel c x y) :
    IsIso (quotDesc (cube.{u} n) R hR (nfHom c) fun h => nf_eq_of_rel c hc ((hRc _ _).1 h)) := by
  have : ∀ U, IsIso ((quotDesc (cube.{u} n) R hR (nfHom c) fun h => nf_eq_of_rel c hc ((hRc _ _).1 h)).app U) := by
    intro U
    rw [isIso_iff_bijective]
    have hq : ∀ x : (cube.{u} n).obj U, (Quot.mk (@R U) x : (quot (cube.{u} n) R hR).obj U) =
        Quot.mk (@R U) (rep c (nf c x)) := fun x => by
      rcases rel_rep c hc hsurj hinj x with h | h
      · exact congrArg _ h
      · exact Quot.sound ((hRc _ _).2 h)
    refine ⟨fun a b hab => ?_, fun F => ⟨Quot.mk _ (rep c F), nf_rep c hc hsurj F⟩⟩
    induction a using Quot.ind with
    | mk x =>
      induction b using Quot.ind with
      | mk y =>
        change nf c x = nf c y at hab
        rw [hq x, hq y, hab]
  exact NatIso.isIso_of_isIso_app _


end Generic

/-! ### The positive and negative pinched cubes -/

end Pinched

end StableAdams.SectionedFibrationClassification
