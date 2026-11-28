module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Reedy
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.CofibrantColimit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constant diagrams on `Π` are Reedy fibrant

For a nonempty word `x`
the run contraction `runContr x : x ↠ x̄` merges each maximal block of equal consecutive signs;
for a word admitting a nonidentity surjection it is the terminal object of the matching index
`∂(x↓Π⁻)` (`isTerminal_runObj`), which is therefore connected; for an alternating word the
matching index is empty. Hence constant diagrams of Kan fibrations are Reedy fibrant
(`constReedyFibrant_piReedy`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

section Runs

variable (x : SWord)

/-- The sign at a natural-number position (`false` out of range). -/
def sAt (i : ℕ) : Bool := if h : i < x.n then x.s ⟨i, h⟩ else false

lemma sAt_fin (i : Fin x.n) : sAt x i = x.s i := by simp [sAt, i.2]

/-- The run index: the number of sign changes up to position `i`. -/
def rIdx : ℕ → ℕ
  | 0 => 0
  | i + 1 => rIdx i + if i + 1 < x.n ∧ sAt x (i + 1) ≠ sAt x i then 1 else 0

lemma rIdx_succ (i : ℕ) :
    rIdx x (i + 1) = rIdx x i + if i + 1 < x.n ∧ sAt x (i + 1) ≠ sAt x i then 1 else 0 := rfl

lemma rIdx_le_succ (i : ℕ) : rIdx x i ≤ rIdx x (i + 1) := by
  rw [rIdx_succ]; omega

lemma rIdx_succ_le (i : ℕ) : rIdx x (i + 1) ≤ rIdx x i + 1 := by
  rw [rIdx_succ]; split_ifs <;> omega

lemma rIdx_mono : Monotone (rIdx x) := monotone_nat_of_le_succ (rIdx_le_succ x)

/-- Equal run index forces equal signs. -/
lemma sAt_eq_of_rIdx_eq {i j : ℕ} (hij : i ≤ j) (hj : j < x.n) (h : rIdx x i = rIdx x j) :
    sAt x i = sAt x j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h1 := rIdx_mono x hij
    have h2 := rIdx_le_succ x j
    have hjj : rIdx x i = rIdx x j := le_antisymm h1 (h ▸ h2)
    rw [ih (by omega) hjj]
    have h3 := rIdx_succ x j
    rw [← h, hjj] at h3
    by_contra hne
    rw [ite_eq_left ⟨hj, Ne.symm hne⟩] at h3
    omega

/-- Constant signs on `[i, j]` force equal run index. -/
lemma rIdx_eq_of_sAt_const {i j : ℕ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k ≤ j → sAt x k = sAt x i) : rIdx x i = rIdx x j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [ih fun k hk hk' => h k hk (by omega), rIdx_succ]
    have e1 := h (j + 1) (by omega) le_rfl
    have e2 := h j hij (by omega)
    rw [ite_eq_right (fun hh => hh.2 (e1.trans e2.symm))]
    rfl

/-- The discrete intermediate value property of the run index. -/
lemma exists_rIdx_eq : ∀ (j k : ℕ), k ≤ rIdx x j → ∃ i ≤ j, rIdx x i = k
  | 0, k, hk => ⟨0, le_rfl, by simp [rIdx] at hk ⊢; omega⟩
  | j + 1, k, hk => by
    by_cases h : k ≤ rIdx x j
    · obtain ⟨i, hi, e⟩ := exists_rIdx_eq j k h
      exact ⟨i, by omega, e⟩
    · exact ⟨j + 1, le_rfl, le_antisymm (by have := rIdx_succ_le x j; omega) hk⟩

/-- The number of runs. -/
def nRuns (x : SWord) : ℕ := rIdx x (x.n - 1) + 1

variable {x} (hx : 0 < x.n)

lemma rIdx_lt (i : Fin x.n) : rIdx x i < nRuns x := by
  have := rIdx_mono x (show (i : ℕ) ≤ x.n - 1 by omega)
  unfold nRuns; omega

include hx in
lemma exists_of_lt_nRuns (k : Fin (nRuns x)) : ∃ i : ℕ, i < x.n ∧ rIdx x i = k := by
  obtain ⟨i, hi, e⟩ := exists_rIdx_eq x (x.n - 1) k (by have := k.2; unfold nRuns at this; omega)
  exact ⟨i, by omega, e⟩

/-- The run-contracted (alternating) word `x̄`. -/
noncomputable def runWord : SWord where
  n := nRuns x
  s k := sAt x (Nat.find (exists_of_lt_nRuns hx k))

lemma runWord_s (i : Fin x.n) : (runWord hx).s ⟨rIdx x i, rIdx_lt i⟩ = x.s i := by
  change sAt x (Nat.find (exists_of_lt_nRuns hx ⟨rIdx x i, rIdx_lt i⟩)) = x.s i
  have hspec := Nat.find_spec (exists_of_lt_nRuns hx ⟨rIdx x i, rIdx_lt i⟩)
  have hmin : Nat.find (exists_of_lt_nRuns hx ⟨rIdx x i, rIdx_lt i⟩) ≤ i :=
    Nat.find_min' _ ⟨i.2, rfl⟩
  rw [← sAt_fin]
  exact sAt_eq_of_rIdx_eq x hmin i.2 hspec.2

/-- **The run contraction** `x ↠ x̄`. -/
noncomputable def runContr : x ⟶ (runWord hx : SWordCat) where
  f i := ⟨rIdx x i, rIdx_lt i⟩
  mono i j hij := Fin.mk_le_mk.2 (rIdx_mono x hij)
  sign i := runWord_s hx i

lemma runContr_surj : surj (runContr hx) := by
  intro k
  obtain ⟨i, hi, e⟩ := exists_of_lt_nRuns hx k
  exact ⟨⟨i, hi⟩, Fin.ext e⟩

end Runs

/-! ### The run contraction is terminal in the matching index -/

section Terminal

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy

variable {x : SWordCat}

lemma injective_of_identities {a b : SWordCat} {α : a ⟶ b} (h : identities SWordCat α) :
    Function.Injective α.f := by
  cases h
  exact Function.injective_id

/-- A surjection identifying two positions identifies their run indices. -/
lemma rIdx_eq_of_map_eq {t : SWordCat} (b : x ⟶ t) {p p' : Fin x.n} (h : b.f p = b.f p') :
    rIdx x p = rIdx x p' := by
  wlog hle : p ≤ p' generalizing p p'
  · exact (this h.symm (le_of_not_ge hle)).symm
  refine rIdx_eq_of_sAt_const x hle fun k hk hk' => ?_
  have hkn : k < x.n := lt_of_le_of_lt hk' p'.2
  have hbk : b.f ⟨k, hkn⟩ = b.f p :=
    le_antisymm (h ▸ b.mono (Fin.mk_le_mk.2 hk')) (b.mono (Fin.mk_le_mk.2 hk))
  rw [sAt_fin x ⟨k, hkn⟩, sAt_fin x p, ← b.sign, ← b.sign, hbk]

variable (hx : 0 < x.n)

/-- The induced map `t → x̄` from a surjection `x ↠ t`. -/
noncomputable def toRun {t : SWordCat} (b : x ⟶ t) (hb : surj b) :
    t ⟶ (runWord hx : SWordCat) where
  f q := (runContr hx).f (Function.surjInv hb q)
  mono q q' hqq' := by
    by_cases h : Function.surjInv hb q ≤ Function.surjInv hb q'
    · exact (runContr hx).mono h
    · have h' : b.f (Function.surjInv hb q') ≤ b.f (Function.surjInv hb q) :=
        b.mono (le_of_not_ge h)
      rw [Function.surjInv_eq hb, Function.surjInv_eq hb] at h'
      rw [le_antisymm hqq' h']
  sign q := by
    have := (runContr hx).sign (Function.surjInv hb q)
    rw [this, ← b.sign, Function.surjInv_eq hb]

lemma comp_toRun {t : SWordCat} (b : x ⟶ t) (hb : surj b) : b ≫ toRun hx b hb = runContr hx := by
  apply SWord.Hom.ext
  funext p
  apply Fin.ext
  exact rIdx_eq_of_map_eq b (Function.surjInv_eq hb (b.f p))

lemma toRun_surj {t : SWordCat} (b : x ⟶ t) (hb : surj b) : surj (toRun hx b hb) := by
  intro k
  obtain ⟨p, hp⟩ := runContr_surj hx k
  refine ⟨b.f p, ?_⟩
  rw [← hp, ← comp_toRun hx b hb]
  rfl

/-- If `x` admits a nonidentity surjection, the run contraction is not an identity. -/
lemma runContr_ne (b : MatchObj surj x) : ¬ identities SWordCat (runContr hx) := by
  intro h
  have hinj := injective_of_identities h
  apply b.ne
  refine identities_of_bijective b.hom ⟨fun p p' hpp' => ?_, b.inv⟩
  have := rIdx_eq_of_map_eq b.hom hpp'
  exact hinj (Fin.ext this)

/-- The run contraction as an object of the matching index. -/
noncomputable def runObj (b : MatchObj surj x) : MatchObj surj x :=
  ⟨_, runContr hx, runContr_surj hx, runContr_ne hx b⟩

/-- **The run contraction is terminal in the matching index.** -/
noncomputable def isTerminal_runObj (b₀ : MatchObj surj x) : IsTerminal (runObj hx b₀) :=
  IsTerminal.ofUniqueHom (fun b => ⟨toRun hx b.hom b.inv, toRun_surj hx b.hom b.inv,
      comp_toRun hx b.hom b.inv⟩)
    (fun b g => by
      apply MatchObj.hom_ext
      apply SWord.Hom.ext
      funext q
      obtain ⟨p, rfl⟩ := b.inv q
      have e1 : (b.hom ≫ g.hom).f p = (runContr hx).f p := congrArg (fun γ => SWord.Hom.f γ p) g.w
      have e2 := congrArg (fun γ => SWord.Hom.f γ p) (comp_toRun hx b.hom b.inv)
      exact e1.trans e2.symm)

end Terminal

/-! ### Constant diagrams are Reedy fibrant -/

section Const

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.Diagonal

attribute [local instance] KanQuillen.modelCategory reedySSetModelCategory
attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

variable {D : Type} [SmallCategory D] {W₁ W₂ : MorphismProperty D}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

/-- If the matching index is connected, the matching map of a constant diagram is an
isomorphism. -/
lemma isIso_matchMap_const_of_isConnected (x : D) [IsConnected (MatchObj W₁ x)]
    (Z : SSet.{u}) : IsIso (matchMap r ((Functor.const D).obj Z) x) := by
  have hl : IsLimit (matchConeAt r ((Functor.const D).obj Z) (le_refl (r.deg x))) :=
    isLimitConstCone (MatchObj W₁ x) Z
  exact (IsLimit.nonempty_isLimit_iff_isIso_lift (limit.isLimit _)).1 ⟨hl⟩

/-- If the matching index is connected, the relative matching map of a constant map is an
isomorphism, hence a fibration. -/
lemma fibration_relMatch_const_of_isConnected (x : D) [IsConnected (MatchObj W₁ x)]
    {A B : SSet.{u}} (p : A ⟶ B) :
    fibrations SSet.{u} (relMatch r ((Functor.const D).map p) x) := by
  have := isIso_matchMap_const_of_isConnected r x B
  have := isIso_matchMap_const_of_isConnected r x A
  have e : relMatch r ((Functor.const D).map p) x =
      matchMap r ((Functor.const D).obj A) x ≫ inv (pullback.snd _ _) := by
    rw [IsIso.eq_comp_inv, relMatch_snd]
  have : IsIso (relMatch r ((Functor.const D).map p) x) := by rw [e]; infer_instance
  exact (HomotopicalAlgebra.fibration_iff _).1 inferInstance

/-- **Constant diagrams of Kan fibrations on `Π` are Reedy fibrant.** -/
theorem constReedyFibrant_piReedy : ConstReedyFibrant.{0, u} piReedy := by
  intro A B p hp x
  by_cases h : IsEmpty (MatchObj surj x)
  · exact fibration_relMatch_const_of_isEmpty piReedy x h p hp
  · obtain ⟨b⟩ := not_isEmpty_iff.1 h
    have hx : 0 < x.n := lt_of_le_of_lt (Nat.zero_le _) (n_lt_of_surj b.hom b.inv b.ne)
    haveI := isConnected_of_isTerminal _ (isTerminal_runObj hx b)
    exact fibration_relMatch_const_of_isConnected piReedy x p

end Const

end StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord
