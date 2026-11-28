module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.RefinementStage
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Runs, strong completed prefixes and their simultaneous common refinement

Fix the stipulated
simplicial model data `D` on `M` (`C_q` has the bifibrant objects and the `q`-simplices of the
mapping objects as arrows; a `q`-arrow `A ⟶ B` is a map `A ⊗ K ⟶ B` for `K = Δ[q]`, and every
construction below works for an arbitrary parameter simplicial set `K`).

* `Run D K i`: a positive run `A₀ → ⋯ → A_i` (`f l : A_l ⊗ K ⟶ A_{l+1}`, `l < i`) of bifibrant
  objects with an ordinary trivial fibration `t : T ⟶ A_i`, `T` bifibrant; indices are natural
  numbers `l ≤ i` (entries beyond `i` are never used); `Run.Hom`: ordinary marked (weak) maps of
  input diagrams;
* `Prefix R`: a completed prefix — `U_i = T` (`top`), trivial fibrations `u_l : U_l ⟶ A_l`
  (`u_i = t`), parameter arrows `g l : U_l ⊗ K ⟶ U_{l+1}` covering the run, all `U_l`
  bifibrant; it is strong (`IsStrong`) if every `U_l ⟶ P_l = A_l ×_{A_{l+1}^K} U_{l+1}^K`
  is a trivial fibration; `Prefix.Hom φ`: maps of prefixes over a map of runs (over every `A_l`,
  compatible with the parameter arrows, `φ_T` on `T`);
* `common`: **two strong prefixes have a common strong prefix** with levelwise trivial-fibration
  morphisms `c¹, c²` to both, identity on `T` and over every `A_l` (`Common`), built by downward
  induction (recursion on the run's tail) with `U*_l = Q(P*_l ×_{P1_l} U¹_l ×_{P2_l} U²_l)`;
* `commonMap`: it is natural in maps of runs and of the supplied prefixes (`CommonMap.n1`,
  `CommonMap.n2`), strictly functorial (`commonMap_id`, `commonMap_comp`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) (K : SSet.{v})

/-! ### Runs and prefixes -/

/-- **A positive run** `A₀ → ⋯ → A_i` in `C_q` with a trivial fibration `t : T ⟶ A_i`. -/
structure Run (i : ℕ) where
  A : ℕ → M
  hA : ∀ l, l ≤ i → cfProperty M (A l)
  f : ∀ l, l < i → (tens D (A l) K ⟶ A (l + 1))
  T : M
  hT : cfProperty M T
  t : T ⟶ A i
  ht : trivialFibrations M t

variable {D K}

/-- **A completed prefix** of a run. -/
structure Prefix {i : ℕ} (R : Run D K i) where
  U : ℕ → M
  hU : ∀ l, l ≤ i → cfProperty M (U l)
  top : U i = R.T
  u : ∀ l, l ≤ i → (U l ⟶ R.A l)
  hu : ∀ l (h : l ≤ i), trivialFibrations M (u l h)
  htop : u i le_rfl = eqToHom top ≫ R.t
  g : ∀ l, l < i → (tens D (U l) K ⟶ U (l + 1))
  hg : ∀ l (h : l < i), g l h ≫ u (l + 1) h = tensMap D (u l h.le) K ≫ R.f l h

variable {i : ℕ} {R R' R'' : Run D K i}

/-- The comparison `U_l ⟶ P_l = A_l ×_{A_{l+1}^K} U_{l+1}^K`. -/
noncomputable def Prefix.toP (P : Prefix R) (l : ℕ) (h : l < i) :
    P.U l ⟶ Pf (R.f l h) (P.u (l + 1) h) :=
  toPf (R.f l h) (P.u (l + 1) h) (P.u l h.le) (P.g l h) (P.hg l h)

/-- **Strong prefixes**: every `U_l ⟶ P_l` is a trivial fibration. -/
def Prefix.IsStrong (P : Prefix R) : Prop := ∀ l (h : l < i), trivialFibrations M (P.toP l h)

/-- **Ordinary marked maps of input diagrams.** -/
structure Run.Hom (R R' : Run D K i) where
  α : ∀ l, l ≤ i → (R.A l ⟶ R'.A l)
  wα : ∀ l (h : l ≤ i), weakEquivalences M (α l h)
  αT : R.T ⟶ R'.T
  wT : weakEquivalences M αT
  hf : ∀ l (h : l < i), R.f l h ≫ α (l + 1) h = tensMap D (α l h.le) K ≫ R'.f l h
  ht : R.t ≫ α i le_rfl = αT ≫ R'.t

/-- The identity map of runs. -/
def Run.Hom.id (R : Run D K i) : Run.Hom R R where
  α _ _ := 𝟙 _
  wα _ _ := (weakEquivalences M).id_mem _
  αT := 𝟙 _
  wT := (weakEquivalences M).id_mem _
  hf _ _ := by rw [Category.comp_id, tensMap_id', Category.id_comp]
  ht := by simp

/-- The composite of maps of runs. -/
def Run.Hom.comp (φ : Run.Hom R R') (φ' : Run.Hom R' R'') : Run.Hom R R'' where
  α l h := φ.α l h ≫ φ'.α l h
  wα l h := (weakEquivalences M).comp_mem _ _ (φ.wα l h) (φ'.wα l h)
  αT := φ.αT ≫ φ'.αT
  wT := (weakEquivalences M).comp_mem _ _ φ.wT φ'.wT
  hf l h := by rw [reassoc_of% (φ.hf l h), φ'.hf l h, ← Category.assoc, ← tensMap_comp']
  ht := by rw [reassoc_of% φ.ht, φ'.ht, Category.assoc]

/-- **Maps of prefixes** over a map of runs. -/
structure Prefix.Hom (φ : Run.Hom R R') (P : Prefix R) (P' : Prefix R') where
  c : ∀ l, l ≤ i → (P.U l ⟶ P'.U l)
  hu : ∀ l (h : l ≤ i), c l h ≫ P'.u l h = P.u l h ≫ φ.α l h
  hg : ∀ l (h : l < i), P.g l h ≫ c (l + 1) h = tensMap D (c l h.le) K ≫ P'.g l h
  htop : c i le_rfl = eqToHom P.top ≫ φ.αT ≫ eqToHom P'.top.symm

/-- The identity map of prefixes. -/
def Prefix.Hom.id (P : Prefix R) : Prefix.Hom (Run.Hom.id R) P P where
  c _ _ := 𝟙 _
  hu _ _ := by simp [Run.Hom.id]
  hg _ _ := by rw [Category.comp_id, tensMap_id', Category.id_comp]
  htop := by simp [Run.Hom.id]

/-- The composite of maps of prefixes. -/
def Prefix.Hom.comp {φ : Run.Hom R R'} {φ' : Run.Hom R' R''} {P : Prefix R} {P' : Prefix R'}
    {P'' : Prefix R''} (ψ : Prefix.Hom φ P P') (ψ' : Prefix.Hom φ' P' P'') :
    Prefix.Hom (φ.comp φ') P P'' where
  c l h := ψ.c l h ≫ ψ'.c l h
  hu l h := by rw [Category.assoc, ψ'.hu, reassoc_of% (ψ.hu l h)]; rfl
  hg l h := by rw [reassoc_of% (ψ.hg l h), ψ'.hg l h, ← Category.assoc, ← tensMap_comp']
  htop := by rw [ψ.htop, ψ'.htop]; simp [Run.Hom.comp]

/-! ### Tails -/

/-- The run `A₁ → ⋯ → A_{i+1}`. -/
def Run.tail (R : Run D K (i + 1)) : Run D K i where
  A l := R.A (l + 1)
  hA l h := R.hA (l + 1) (Nat.succ_le_succ h)
  f l h := R.f (l + 1) (Nat.succ_lt_succ h)
  T := R.T
  hT := R.hT
  t := R.t
  ht := R.ht

variable {S S' S'' : Run D K (i + 1)}

/-- The tail of a prefix. -/
def Prefix.tail (P : Prefix S) : Prefix S.tail where
  U l := P.U (l + 1)
  hU l h := P.hU (l + 1) (Nat.succ_le_succ h)
  top := P.top
  u l h := P.u (l + 1) (Nat.succ_le_succ h)
  hu l h := P.hu (l + 1) (Nat.succ_le_succ h)
  htop := P.htop
  g l h := P.g (l + 1) (Nat.succ_lt_succ h)
  hg l h := P.hg (l + 1) (Nat.succ_lt_succ h)

lemma Prefix.IsStrong.tail {P : Prefix S} (hP : P.IsStrong) : P.tail.IsStrong :=
  fun l h => hP (l + 1) (Nat.succ_lt_succ h)

/-- The tail of a map of runs. -/
def Run.Hom.tail (φ : Run.Hom S S') : Run.Hom S.tail S'.tail where
  α l h := φ.α (l + 1) (Nat.succ_le_succ h)
  wα l h := φ.wα (l + 1) (Nat.succ_le_succ h)
  αT := φ.αT
  wT := φ.wT
  hf l h := φ.hf (l + 1) (Nat.succ_lt_succ h)
  ht := φ.ht

/-- The tail of a map of prefixes. -/
def Prefix.Hom.tail {φ : Run.Hom S S'} {P : Prefix S} {P' : Prefix S'} (ψ : Prefix.Hom φ P P') :
    Prefix.Hom φ.tail P.tail P'.tail where
  c l h := ψ.c (l + 1) (Nat.succ_le_succ h)
  hu l h := ψ.hu (l + 1) (Nat.succ_le_succ h)
  hg l h := ψ.hg (l + 1) (Nat.succ_lt_succ h)
  htop := ψ.htop

/-! ### The common refinement -/

/-- **A common strong prefix** of `P1` and `P2` with trivial-fibration comparisons, identity on
`T` and over every `A_l`. -/
structure Common (R : Run D K i) (P1 P2 : Prefix R) where
  P : Prefix R
  strong : P.IsStrong
  c1 : Prefix.Hom (Run.Hom.id R) P P1
  c2 : Prefix.Hom (Run.Hom.id R) P P2
  tc1 : ∀ l (h : l ≤ i), trivialFibrations M (c1.c l h)
  tc2 : ∀ l (h : l ≤ i), trivialFibrations M (c2.c l h)

omit [SimplicialCategory M] in
lemma eqToHom_trivFib {X Y : M} (h : X = Y) : trivialFibrations M (eqToHom h) := by
  subst h; exact (trivialFibrations M).id_mem _

/-- The constant prefix `U = T` of a run of length zero. -/
def zeroPrefix (R : Run D K 0) : Prefix R where
  U _ := R.T
  hU _ _ := R.hT
  top := rfl
  u l h := R.t ≫ eqToHom (congrArg R.A (Nat.le_zero.1 h).symm)
  hu l h := (trivialFibrations M).comp_mem _ _ R.ht (eqToHom_trivFib _)
  htop := by simp
  g l h := absurd h (Nat.not_lt_zero l)
  hg l h := absurd h (Nat.not_lt_zero l)

/-- The comparison of the constant prefix with any prefix of a run of length zero. -/
def zeroHom (R : Run D K 0) (P : Prefix R) : Prefix.Hom (Run.Hom.id R) (zeroPrefix R) P where
  c l h := eqToHom (P.top.symm.trans (congrArg P.U (Nat.le_zero.1 h).symm))
  hu l h := by
    obtain rfl := Nat.le_zero.1 h
    simp [zeroPrefix, Run.Hom.id, P.htop]
  hg l h := absurd h (Nat.not_lt_zero l)
  htop := by
    show eqToHom _ = eqToHom (rfl : R.T = R.T) ≫ 𝟙 R.T ≫ eqToHom P.top.symm
    simp

/-- **Base case**: length zero. -/
def commonZero (R : Run D K 0) (P1 P2 : Prefix R) : Common R P1 P2 where
  P := zeroPrefix R
  strong l h := absurd h (Nat.not_lt_zero l)
  c1 := zeroHom R P1
  c2 := zeroHom R P2
  tc1 l h := eqToHom_trivFib (P1.top.symm.trans (congrArg P1.U (Nat.le_zero.1 h).symm))
  tc2 l h := eqToHom_trivFib (P2.top.symm.trans (congrArg P2.U (Nat.le_zero.1 h).symm))

/-- The objects of the new prefix. -/
def consU (V : M) (U : ℕ → M) (l : ℕ) : M := Nat.casesOn l V U

section Succ

variable (S) {P1 P2 : Prefix S} (s1 : P1.IsStrong) (s2 : P2.IsStrong)
  (C : Common S.tail P1.tail P2.tail)

/-- The stage input at level `0` from the common refinement of the tails. -/
noncomputable def stIn : StIn D K where
  A₀ := S.A 0
  A₁ := S.A 1
  hA₀ := S.hA 0 (Nat.zero_le _)
  f := S.f 0 (Nat.succ_pos i)
  Us := C.P.U 0
  U1 := P1.U 1
  U2 := P2.U 1
  us := C.P.u 0 (Nat.zero_le _)
  u1 := P1.u 1 (Nat.succ_le_succ (Nat.zero_le _))
  u2 := P2.u 1 (Nat.succ_le_succ (Nat.zero_le _))
  hus := C.P.hu 0 (Nat.zero_le _)
  c1 := C.c1.c 0 (Nat.zero_le _)
  c2 := C.c2.c 0 (Nat.zero_le _)
  hc1 := (C.c1.hu 0 (Nat.zero_le _)).trans (Category.comp_id _)
  hc2 := (C.c2.hu 0 (Nat.zero_le _)).trans (Category.comp_id _)
  tc1 := C.tc1 0 (Nat.zero_le _)
  tc2 := C.tc2 0 (Nat.zero_le _)
  V1 := P1.U 0
  V2 := P2.U 0
  v1 := P1.u 0 (Nat.zero_le _)
  v2 := P2.u 0 (Nat.zero_le _)
  h1 := P1.g 0 (Nat.succ_pos i)
  h2 := P2.g 0 (Nat.succ_pos i)
  hh1 := P1.hg 0 (Nat.succ_pos i)
  hh2 := P2.hg 0 (Nat.succ_pos i)
  st1 := s1 0 (Nat.succ_pos i)
  st2 := s2 0 (Nat.succ_pos i)

include s1 s2 in
/-- The new prefix. -/
noncomputable def consPrefix : Prefix S where
  U := consU (stIn S s1 s2 C).stV C.P.U
  hU l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).stage_spec.1
    | l + 1, h => C.P.hU l (Nat.le_of_succ_le_succ h)
  top := C.P.top
  u l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).vS
    | l + 1, h => C.P.u l (Nat.le_of_succ_le_succ h)
  hu l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).stage_spec.2.1
    | l + 1, h => C.P.hu l (Nat.le_of_succ_le_succ h)
  htop := C.P.htop
  g l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).hS
    | l + 1, h => C.P.g l (Nat.lt_of_succ_lt_succ h)
  hg l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).hS_us
    | l + 1, h => C.P.hg l (Nat.lt_of_succ_lt_succ h)

lemma consPrefix_strong : (consPrefix S s1 s2 C).IsStrong := fun l h =>
  match l, h with
  | 0, _ => (stIn S s1 s2 C).stage_spec.2.2.1
  | l + 1, h => C.strong l (Nat.lt_of_succ_lt_succ h)

/-- The new comparison with `P1`. -/
noncomputable def consC1 : Prefix.Hom (Run.Hom.id S) (consPrefix S s1 s2 C) P1 where
  c l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).d1
    | l + 1, h => C.c1.c l (Nat.le_of_succ_le_succ h)
  hu l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).d1_v1.trans (Category.comp_id _).symm
    | l + 1, h => C.c1.hu l (Nat.le_of_succ_le_succ h)
  hg l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).d1_h1.symm
    | l + 1, h => C.c1.hg l (Nat.lt_of_succ_lt_succ h)
  htop := C.c1.htop

/-- The new comparison with `P2`. -/
noncomputable def consC2 : Prefix.Hom (Run.Hom.id S) (consPrefix S s1 s2 C) P2 where
  c l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).d2
    | l + 1, h => C.c2.c l (Nat.le_of_succ_le_succ h)
  hu l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).d2_v2.trans (Category.comp_id _).symm
    | l + 1, h => C.c2.hu l (Nat.le_of_succ_le_succ h)
  hg l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).d2_h2.symm
    | l + 1, h => C.c2.hg l (Nat.lt_of_succ_lt_succ h)
  htop := C.c2.htop

/-- **Inductive step.** -/
noncomputable def commonSucc : Common S P1 P2 where
  P := consPrefix S s1 s2 C
  strong := consPrefix_strong S s1 s2 C
  c1 := consC1 S s1 s2 C
  c2 := consC2 S s1 s2 C
  tc1 l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).stage_spec.2.2.2.1
    | l + 1, h => C.tc1 l (Nat.le_of_succ_le_succ h)
  tc2 l h := match l, h with
    | 0, _ => (stIn S s1 s2 C).stage_spec.2.2.2.2
    | l + 1, h => C.tc2 l (Nat.le_of_succ_le_succ h)

end Succ

/-- **The common strong prefix**, by downward induction. -/
noncomputable def commonAux (i : ℕ) : ∀ (R : Run D K i) (P1 P2 : Prefix R),
    P1.IsStrong → P2.IsStrong → Common R P1 P2 :=
  Nat.rec (motive := fun i => ∀ (R : Run D K i) (P1 P2 : Prefix R),
      P1.IsStrong → P2.IsStrong → Common R P1 P2)
    (fun R P1 P2 _ _ => commonZero R P1 P2)
    (fun _ ih R _ _ s1 s2 => commonSucc R s1 s2 (ih R.tail _ _ s1.tail s2.tail)) i

/-- **The common strong prefix**, by downward induction. -/
noncomputable def common (R : Run D K i) (P1 P2 : Prefix R) (s1 : P1.IsStrong)
    (s2 : P2.IsStrong) : Common R P1 P2 :=
  commonAux i R P1 P2 s1 s2

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix
