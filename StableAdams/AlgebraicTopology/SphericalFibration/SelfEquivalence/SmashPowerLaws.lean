module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.IndexedPower
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The graded smash-power structure maps and their graded laws

For a pointed simplicial set `X` and the family `F_X(0) = ∗`, `F_X(n) = X^{∧n}`
(`StableAdams.SectionedFibrationClassification.SmashPow.FX`), `mulMap X i j : F_X(i) × F_X(j) → F_X(i + j)` is the original
structure map: the quotient followed by block concatenation for positive ranks (`mulPos`), and
the cartesian-unit identification when a rank is zero (`mulZeroLeft`, `mulZeroRight`); the grade
zero is the point, never `S⁰`.

The associativity, unit, collapse and block-exchange identities are stated as equalities of
graded simplices `⟨n, a⟩ : Σ n, F_X(n)_U`, so that the flat-rank identifications are explicit.
`swapIso X i j : F_X(i + j) ≅ F_X(i + j)` is the fixed block-exchange permutation (the identity if
a rank is zero), with `⟨i + j, τ(a ⊗ b)⟩ = ⟨j + i, b ⊗ a⟩`.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ContData

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SmashPow

variable (X : SmashPow.PtSSet.{u})

/-- **The original structure maps** `F_X(i) × F_X(j) → F_X(i + j)`. -/
def mulMap : (i j : ℕ) → (prodPt (FX X i) (FX X j) ⟶ FX X (i + j))
  | 0, j => mulZeroLeft X j ≫ eqToHom (congrArg (FX X) (Nat.zero_add j).symm)
  | i + 1, 0 => mulZeroRight X (i + 1)
  | i + 1, j + 1 => mulPos X i j

variable {X}

/-- The structure map on simplices. -/
def mul {U : SimplexCategoryᵒᵖ} {i j : ℕ} (a : ((FX X i).obj U).X) (b : ((FX X j).obj U).X) :
    ((FX X (i + j)).obj U).X :=
  ((mulMap X i j).app U).toFun (a, b)

lemma mul_natural {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) {i j : ℕ} (a : ((FX X i).obj U).X)
    (b : ((FX X j).obj U).X) :
    mul (((FX X i).map θ).toFun a) (((FX X j).map θ).toFun b) = ((FX X (i + j)).map θ).toFun (mul a b) :=
  congrFun (congrArg Pointed.Hom.toFun ((mulMap X i j).naturality θ)) (a, b)

variable (X) in
/-- Graded simplices. -/
abbrev GS (U : SimplexCategoryᵒᵖ) : Type u := Σ n, ((FX X n).obj U).X

lemma sig_eqToHom {U : SimplexCategoryᵒᵖ} {n m : ℕ} (e : n = m) (x : ((FX X n).obj U).X) :
    (⟨m, ((eqToHom (congrArg (FX X) e)).app U).toFun x⟩ : GS X U) = ⟨n, x⟩ := by
  subst e; rfl

/-- **Zero rank on the left** is the cartesian-unit identification. -/
lemma mul_zero_left {U : SimplexCategoryᵒᵖ} (j : ℕ) (a : ((FX X 0).obj U).X) (b : ((FX X j).obj U).X) :
    (⟨0 + j, mul a b⟩ : GS X U) = ⟨j, b⟩ :=
  sig_eqToHom (Nat.zero_add j).symm b

/-- **Zero rank on the right** is the cartesian-unit identification. -/
lemma mul_zero_right {U : SimplexCategoryᵒᵖ} : ∀ (i : ℕ) (a : ((FX X i).obj U).X)
    (b : ((FX X 0).obj U).X), (⟨i + 0, mul a b⟩ : GS X U) = ⟨i, a⟩
  | 0, a, b => (mul_zero_left 0 a b).trans (by congr 1)
  | _ + 1, _, _ => rfl

lemma mul_congr_left {U : SimplexCategoryᵒᵖ} {n n' : ℕ} {a : ((FX X n).obj U).X}
    {a' : ((FX X n').obj U).X} (h : (⟨n, a⟩ : GS X U) = ⟨n', a'⟩) {k : ℕ} (c : ((FX X k).obj U).X) :
    (⟨n + k, mul a c⟩ : GS X U) = ⟨n' + k, mul a' c⟩ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h']

lemma mul_congr_right {U : SimplexCategoryᵒᵖ} {k : ℕ} (a : ((FX X k).obj U).X) {n n' : ℕ}
    {c : ((FX X n).obj U).X} {c' : ((FX X n').obj U).X} (h : (⟨n, c⟩ : GS X U) = ⟨n', c'⟩) :
    (⟨k + n, mul a c⟩ : GS X U) = ⟨k + n', mul a c'⟩ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h']

/-! ### Positive ranks -/

/-- Reindexing of flat ranks along an equality. -/
def finCast {n m : ℕ} (e : n = m) : FinU.{u} n ≃ FinU.{u} m :=
  Equiv.ulift.trans ((finCongr e).trans Equiv.ulift.symm)

lemma sig_some_cast {U : SimplexCategoryᵒᵖ} {n m : ℕ} (e : n = m) (T : Tup X (FinU.{u} (n + 1)) U) :
    (⟨n + 1, (some T : ((FX X (n + 1)).obj U).X)⟩ : GS X U) =
      ⟨m + 1, (some (reTup (finCast (congrArg (· + 1) e)) T) : ((FX X (m + 1)).obj U).X)⟩ := by
  subst e
  congr 2

lemma mul_some {U : SimplexCategoryᵒᵖ} {i j : ℕ} (x : Tup X (FinU.{u} (i + 1)) U)
    (y : Tup X (FinU.{u} (j + 1)) U) :
    mul (i := i + 1) (j := j + 1) (some x) (some y) =
      some (reTup (blockEquiv.{u} (i + 1) (j + 1)) (sumTup x y)) :=
  mulPos_some x y

lemma mul_some_of {U : SimplexCategoryᵒᵖ} {i j : ℕ} {a : ((FX X (i + 1)).obj U).X}
    {b : ((FX X (j + 1)).obj U).X} {x : Tup X (FinU.{u} (i + 1)) U} {y : Tup X (FinU.{u} (j + 1)) U}
    (ha : a = some x) (hb : b = some y) :
    mul a b = some (reTup (blockEquiv.{u} (i + 1) (j + 1)) (sumTup x y)) := by
  subst ha hb; exact mulPos_some x y

lemma mul_none_left {U : SimplexCategoryᵒᵖ} {i j : ℕ} (v : ((FX X (j + 1)).obj U).X) :
    mul (i := i + 1) (j := j + 1) (none : Option (Tup X (FinU.{u} (i + 1)) U)) v = none :=
  mulPos_pt_left v

lemma mul_none_right {U : SimplexCategoryᵒᵖ} {i j : ℕ} (v : ((FX X (i + 1)).obj U).X) :
    mul (i := i + 1) (j := j + 1) v (none : Option (Tup X (FinU.{u} (j + 1)) U)) = none :=
  mulPos_pt_right v

/-- **Positive ranks absorb the basepoint** (left). -/
lemma mul_pt_left {U : SimplexCategoryᵒᵖ} {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (b : ((FX X j).obj U).X) :
    mul ((FX X i).obj U).point b = ((FX X (i + j)).obj U).point := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
  exact mul_none_left b

/-- **Positive ranks absorb the basepoint** (right). -/
lemma mul_pt_right {U : SimplexCategoryᵒᵖ} {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (a : ((FX X i).obj U).X) :
    mul a ((FX X j).obj U).point = ((FX X (i + j)).obj U).point := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
  exact mul_none_right a

lemma sig_pt {U : SimplexCategoryᵒᵖ} {n m : ℕ} (e : n = m) :
    (⟨n, ((FX X n).obj U).point⟩ : GS X U) = ⟨m, ((FX X m).obj U).point⟩ := by
  subst e; rfl

lemma opt_cases {U : SimplexCategoryᵒᵖ} {n : ℕ} (a : ((FX X (n + 1)).obj U).X) :
    a = ((FX X (n + 1)).obj U).point ∨ ∃ x : Tup X (FinU.{u} (n + 1)) U, a = some x := by
  rcases a with _ | x
  · exact Or.inl rfl
  · exact Or.inr ⟨x, rfl⟩

/-! ### Graded associativity -/

/-- **Associativity of the structure maps**, as graded simplices. -/
theorem mul_assoc_sig {U : SimplexCategoryᵒᵖ} : ∀ (i j k : ℕ) (a : ((FX X i).obj U).X)
    (b : ((FX X j).obj U).X) (c : ((FX X k).obj U).X),
    (⟨i + j + k, mul (mul a b) c⟩ : GS X U) = ⟨i + (j + k), mul a (mul b c)⟩
  | 0, j, k, a, b, c => (mul_congr_left (mul_zero_left j a b) c).trans
      (mul_zero_left (j + k) a (mul b c)).symm
  | i + 1, 0, k, a, b, c => (mul_congr_left (mul_zero_right (i + 1) a b) c).trans
      (mul_congr_right a (mul_zero_left k b c)).symm
  | i + 1, j + 1, 0, a, b, c => (mul_zero_right (i + 1 + (j + 1)) (mul a b) c).trans
      (mul_congr_right a (mul_zero_right (j + 1) b c)).symm
  | i + 1, j + 1, k + 1, a, b, c => by
    have p1 : 0 < i + 1 := Nat.succ_pos _
    have p2 : 0 < j + 1 := Nat.succ_pos _
    have p3 : 0 < k + 1 := Nat.succ_pos _
    have p12 : 0 < i + 1 + (j + 1) := by omega
    have p23 : 0 < j + 1 + (k + 1) := by omega
    have e : i + 1 + (j + 1) + (k + 1) = i + 1 + (j + 1 + (k + 1)) := by omega
    rcases opt_cases a with ha | ⟨x, ha⟩
    · rw [ha, mul_pt_left (i := i + 1) (j := j + 1) p1 p2, mul_pt_left (i := i + 1 + (j + 1)) (j := k + 1) p12 p3,
        mul_pt_left (i := i + 1) (j := j + 1 + (k + 1)) p1 p23]
      exact sig_pt e
    rcases opt_cases b with hb | ⟨y, hb⟩
    · rw [hb, mul_pt_right (i := i + 1) (j := j + 1) p1 p2, mul_pt_left (i := i + 1 + (j + 1)) (j := k + 1) p12 p3,
        mul_pt_left (i := j + 1) (j := k + 1) p2 p3, mul_pt_right (i := i + 1) (j := j + 1 + (k + 1)) p1 p23]
      exact sig_pt e
    rcases opt_cases c with hc | ⟨z, hc⟩
    · rw [hc, mul_pt_right (i := i + 1 + (j + 1)) (j := k + 1) p12 p3, mul_pt_right (i := j + 1) (j := k + 1) p2 p3,
        mul_pt_right (i := i + 1) (j := j + 1 + (k + 1)) p1 p23]
      exact sig_pt e
    have h1 : mul (mul a b) c = some (reTup (blockEquiv.{u} (i + 1 + (j + 1)) (k + 1))
        (sumTup (reTup (blockEquiv.{u} (i + 1) (j + 1)) (sumTup x y)) z)) :=
      mul_some_of (mul_some_of ha hb) hc
    have h2 : mul a (mul b c) = some (reTup (blockEquiv.{u} (i + 1) (j + 1 + (k + 1)))
        (sumTup x (reTup (blockEquiv.{u} (j + 1) (k + 1)) (sumTup y z)))) :=
      mul_some_of ha (mul_some_of hb hc)
    rw [h1, h2]
    refine (sig_some_cast (n := i + 1 + (j + 1) + k) (m := i + 1 + (j + 1 + k)) (by omega) _).trans ?_
    have h := mulPos_assoc (X := X) x y z
    exact congrArg (fun T => (⟨i + 1 + (j + 1 + k) + 1, (some T : ((FX X (i + 1 + (j + 1 + k) + 1)).obj U).X)⟩ :
      GS X U)) h

/-! ### Surjectivity -/

lemma reTup_symm_apply {A B : Type u} (e : A ≃ B) {U : SimplexCategoryᵒᵖ} (T : Tup X B U) :
    reTup e (reTup e.symm T) = T :=
  Subtype.ext (funext fun b => congrArg T.1 (e.apply_symm_apply b))

lemma sumTup_l_r {A B : Type u} {U : SimplexCategoryᵒᵖ} (Z : Tup X (A ⊕ B) U) :
    sumTup (lTup Z) (rTup Z) = Z :=
  Subtype.ext (funext fun c => by cases c <;> rfl)

/-- **The structure maps are surjective** in each degree. -/
theorem mul_surjective {U : SimplexCategoryᵒᵖ} : ∀ (i j : ℕ) (c : ((FX X (i + j)).obj U).X),
    ∃ (a : ((FX X i).obj U).X) (b : ((FX X j).obj U).X), mul a b = c
  | 0, j, c => by
    refine ⟨PUnit.unit, ((eqToHom (congrArg (FX X) (Nat.zero_add j))).app U).toFun c, ?_⟩
    have h := (mul_zero_left (X := X) (U := U) j PUnit.unit
      (((eqToHom (congrArg (FX X) (Nat.zero_add j))).app U).toFun c)).trans
      (sig_eqToHom (X := X) (U := U) (Nat.zero_add j) c)
    exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  | i + 1, 0, c => ⟨c, PUnit.unit, rfl⟩
  | i + 1, j + 1, c => by
    rcases c with _ | T
    · exact ⟨none, none, mul_none_left _⟩
    · let Z := reTup (blockEquiv.{u} (i + 1) (j + 1)).symm T
      refine ⟨some (lTup Z), some (rTup Z), ?_⟩
      rw [mul_some, sumTup_l_r, reTup_symm_apply]

/-! ### The fixed block exchange -/

/-- The block-exchange bijection of `Fin (i + 1 + (j + 1))`. -/
def swapE (i j : ℕ) : FinU.{u} (i + 1 + (j + 1)) ≃ FinU.{u} (i + 1 + (j + 1)) :=
  ((blockEquiv.{u} (i + 1) (j + 1)).symm.trans (Equiv.sumComm _ _)).trans
    ((blockEquiv.{u} (j + 1) (i + 1)).trans (finCast (Nat.add_comm (j + 1) (i + 1))))

variable (X) in
/-- **The fixed block-exchange isomorphism** of `F_X(i + j)`; the identity if a rank is zero. -/
def swapIso : (i j : ℕ) → (FX X (i + j) ≅ FX X (i + j))
  | 0, _ => Iso.refl _
  | _ + 1, 0 => Iso.refl _
  | i + 1, j + 1 => powIso X (swapE i j)

/-- **The block exchange carries `a ⊗ b` to `b ⊗ a`**, as graded simplices. -/
theorem swap_mul_sig {U : SimplexCategoryᵒᵖ} : ∀ (i j : ℕ) (a : ((FX X i).obj U).X)
    (b : ((FX X j).obj U).X),
    (⟨i + j, ((swapIso X i j).hom.app U).toFun (mul a b)⟩ : GS X U) = ⟨j + i, mul b a⟩
  | 0, j, a, b => (mul_zero_left j a b).trans (mul_zero_right j b a).symm
  | i + 1, 0, a, b => (mul_zero_right (i + 1) a b).trans (mul_zero_left (i + 1) b a).symm
  | i + 1, j + 1, a, b => by
    have p1 : 0 < i + 1 := Nat.succ_pos _
    have p2 : 0 < j + 1 := Nat.succ_pos _
    have e : i + 1 + (j + 1) = j + 1 + (i + 1) := by omega
    rcases opt_cases a with ha | ⟨x, ha⟩
    · rw [ha, mul_pt_left (i := i + 1) (j := j + 1) p1 p2, mul_pt_right (i := j + 1) (j := i + 1) p2 p1]
      exact (congrArg (fun z => (⟨i + 1 + (j + 1), z⟩ : GS X U)) ((swapIso X (i + 1) (j + 1)).hom.app U).map_point).trans
        (sig_pt e)
    rcases opt_cases b with hb | ⟨y, hb⟩
    · rw [hb, mul_pt_right (i := i + 1) (j := j + 1) p1 p2, mul_pt_left (i := j + 1) (j := i + 1) p2 p1]
      exact (congrArg (fun z => (⟨i + 1 + (j + 1), z⟩ : GS X U)) ((swapIso X (i + 1) (j + 1)).hom.app U).map_point).trans
        (sig_pt e)
    rw [mul_some_of ha hb, mul_some_of hb ha]
    change (⟨i + 1 + (j + 1), some (reTup (swapE i j) (reTup (blockEquiv.{u} (i + 1) (j + 1)) (sumTup x y)))⟩ :
      GS X U) = _
    have h := mulPos_swap (X := X) x y
    have e1 : reTup (swapE i j) (reTup (blockEquiv.{u} (i + 1) (j + 1)) (sumTup x y)) =
        reTup (finCast (Nat.add_comm (j + 1) (i + 1))) (reTup (blockEquiv.{u} (j + 1) (i + 1)) (sumTup y x)) := by
      rw [h]; rfl
    rw [e1]
    exact (sig_some_cast (n := j + 1 + i) (m := i + 1 + j) (by omega) _).symm.trans rfl

end StableAdams.ConnectiveComplexKTheory.ContData
