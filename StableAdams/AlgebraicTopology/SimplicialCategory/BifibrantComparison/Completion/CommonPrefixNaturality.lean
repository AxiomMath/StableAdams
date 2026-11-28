module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CommonPrefix
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.RefinementStageMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the common strong prefix

The common strong
prefix is natural in ordinary marked maps of input diagrams and in maps of the supplied prefixes.
For a map of runs `φ` and maps of prefixes `ψ¹, ψ²` over it, `commonMap φ ψ¹ ψ²` is a map of the
common prefixes over `φ`, commuting with the comparisons (`CommonMap.n1`, `CommonMap.n2`), and it
is strictly functorial (`commonMap_id`, `commonMap_comp`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

variable {i : ℕ} {R R' : Run D K i}

/-- **A map of common prefixes** over `φ`, natural with respect to the comparisons. -/
structure CommonMap (φ : Run.Hom R R') {P1 P2 : Prefix R} {Q1 Q2 : Prefix R'}
    (ψ1 : Prefix.Hom φ P1 Q1) (ψ2 : Prefix.Hom φ P2 Q2) (C : Common R P1 P2)
    (C' : Common R' Q1 Q2) where
  m : Prefix.Hom φ C.P C'.P
  n1 : ∀ l (h : l ≤ i), m.c l h ≫ C'.c1.c l h = C.c1.c l h ≫ ψ1.c l h
  n2 : ∀ l (h : l ≤ i), m.c l h ≫ C'.c2.c l h = C.c2.c l h ≫ ψ2.c l h

/-- Base case. -/
def commonMapZero {R R' : Run D K 0} (φ : Run.Hom R R') {P1 P2 : Prefix R} {Q1 Q2 : Prefix R'}
    (ψ1 : Prefix.Hom φ P1 Q1) (ψ2 : Prefix.Hom φ P2 Q2) :
    CommonMap φ ψ1 ψ2 (commonZero R P1 P2) (commonZero R' Q1 Q2) where
  m :=
    { c := fun _ _ => φ.αT
      hu := fun l h => by
        obtain rfl := Nat.le_zero.1 h
        simp [commonZero, zeroPrefix, φ.ht]
      hg := fun l h => absurd h (Nat.not_lt_zero l)
      htop := by
        show φ.αT = eqToHom (rfl : R.T = R.T) ≫ φ.αT ≫ eqToHom (rfl : R'.T = R'.T)
        simp }
  n1 l h := by
    obtain rfl := Nat.le_zero.1 h
    show φ.αT ≫ eqToHom (Q1.top.symm.trans (congrArg Q1.U (Nat.le_zero.1 h).symm)) =
      eqToHom (P1.top.symm.trans (congrArg P1.U (Nat.le_zero.1 h).symm)) ≫ ψ1.c 0 h
    rw [ψ1.htop]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  n2 l h := by
    obtain rfl := Nat.le_zero.1 h
    show φ.αT ≫ eqToHom (Q2.top.symm.trans (congrArg Q2.U (Nat.le_zero.1 h).symm)) =
      eqToHom (P2.top.symm.trans (congrArg P2.U (Nat.le_zero.1 h).symm)) ≫ ψ2.c 0 h
    rw [ψ2.htop]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

section Succ

variable {S S' : Run D K (i + 1)} (φ : Run.Hom S S') {P1 P2 : Prefix S} {Q1 Q2 : Prefix S'}
  (ψ1 : Prefix.Hom φ P1 Q1) (ψ2 : Prefix.Hom φ P2 Q2) {s1 : P1.IsStrong} {s2 : P2.IsStrong}
  {t1 : Q1.IsStrong} {t2 : Q2.IsStrong} {C : Common S.tail P1.tail P2.tail}
  {C' : Common S'.tail Q1.tail Q2.tail} (mt : CommonMap φ.tail ψ1.tail ψ2.tail C C')

/-- The map of stage inputs at level `0`. -/
noncomputable def stHom : StIn.Hom (stIn S s1 s2 C) (stIn S' t1 t2 C') where
  α₀ := φ.α 0 (Nat.zero_le _)
  α₁ := φ.α 1 (Nat.succ_le_succ (Nat.zero_le _))
  hf := φ.hf 0 (Nat.succ_pos i)
  βs := mt.m.c 0 (Nat.zero_le _)
  β1 := ψ1.c 1 (Nat.succ_le_succ (Nat.zero_le _))
  β2 := ψ2.c 1 (Nat.succ_le_succ (Nat.zero_le _))
  hus := (mt.m.hu 0 (Nat.zero_le _)).symm
  hu1 := (ψ1.hu 1 (Nat.succ_le_succ (Nat.zero_le _))).symm
  hu2 := (ψ2.hu 1 (Nat.succ_le_succ (Nat.zero_le _))).symm
  hc1 := (mt.n1 0 (Nat.zero_le _)).symm
  hc2 := (mt.n2 0 (Nat.zero_le _)).symm
  γ1 := ψ1.c 0 (Nat.zero_le _)
  γ2 := ψ2.c 0 (Nat.zero_le _)
  hv1 := (ψ1.hu 0 (Nat.zero_le _)).symm
  hv2 := (ψ2.hu 0 (Nat.zero_le _)).symm
  hh1 := ψ1.hg 0 (Nat.succ_pos i)
  hh2 := ψ2.hg 0 (Nat.succ_pos i)

/-- **Inductive step.** -/
noncomputable def commonMapSucc :
    CommonMap φ ψ1 ψ2 (commonSucc S s1 s2 C) (commonSucc S' t1 t2 C') where
  m :=
    { c := fun l h => match l, h with
        | 0, _ => (stHom φ ψ1 ψ2 mt).stMap
        | l + 1, h => mt.m.c l (Nat.le_of_succ_le_succ h)
      hu := fun l h => match l, h with
        | 0, _ => (stHom φ ψ1 ψ2 mt).stMap_vS
        | l + 1, h => mt.m.hu l (Nat.le_of_succ_le_succ h)
      hg := fun l h => match l, h with
        | 0, _ => (stHom φ ψ1 ψ2 mt).stMap_hS.symm
        | l + 1, h => mt.m.hg l (Nat.lt_of_succ_lt_succ h)
      htop := mt.m.htop }
  n1 l h := match l, h with
    | 0, _ => (stHom φ ψ1 ψ2 mt).stMap_d1
    | l + 1, h => mt.n1 l (Nat.le_of_succ_le_succ h)
  n2 l h := match l, h with
    | 0, _ => (stHom φ ψ1 ψ2 mt).stMap_d2
    | l + 1, h => mt.n2 l (Nat.le_of_succ_le_succ h)

end Succ

/-- **The natural map of common prefixes.** -/
noncomputable def commonMapAux (i : ℕ) : ∀ {R R' : Run D K i} (φ : Run.Hom R R')
    {P1 P2 : Prefix R} {Q1 Q2 : Prefix R'} (ψ1 : Prefix.Hom φ P1 Q1) (ψ2 : Prefix.Hom φ P2 Q2)
    (s1 : P1.IsStrong) (s2 : P2.IsStrong) (t1 : Q1.IsStrong) (t2 : Q2.IsStrong),
    CommonMap φ ψ1 ψ2 (commonAux i R P1 P2 s1 s2) (commonAux i R' Q1 Q2 t1 t2) :=
  Nat.rec (motive := fun i => ∀ {R R' : Run D K i} (φ : Run.Hom R R')
      {P1 P2 : Prefix R} {Q1 Q2 : Prefix R'} (ψ1 : Prefix.Hom φ P1 Q1) (ψ2 : Prefix.Hom φ P2 Q2)
      (s1 : P1.IsStrong) (s2 : P2.IsStrong) (t1 : Q1.IsStrong) (t2 : Q2.IsStrong),
      CommonMap φ ψ1 ψ2 (commonAux i R P1 P2 s1 s2) (commonAux i R' Q1 Q2 t1 t2))
    (fun φ _ _ _ _ ψ1 ψ2 _ _ _ _ => commonMapZero φ ψ1 ψ2)
    (fun _ ih _ _ φ _ _ _ _ ψ1 ψ2 s1 s2 t1 t2 =>
      commonMapSucc φ ψ1 ψ2 (ih φ.tail ψ1.tail ψ2.tail s1.tail s2.tail t1.tail t2.tail)) i

/-- **The natural map of common prefixes** `common R P¹ P² ⟶ common R' Q¹ Q²`. -/
noncomputable def commonMap (φ : Run.Hom R R') {P1 P2 : Prefix R} {Q1 Q2 : Prefix R'}
    (ψ1 : Prefix.Hom φ P1 Q1) (ψ2 : Prefix.Hom φ P2 Q2) (s1 : P1.IsStrong) (s2 : P2.IsStrong)
    (t1 : Q1.IsStrong) (t2 : Q2.IsStrong) :
    CommonMap φ ψ1 ψ2 (common R P1 P2 s1 s2) (common R' Q1 Q2 t1 t2) :=
  commonMapAux i φ ψ1 ψ2 s1 s2 t1 t2

/-! ### Strict functoriality -/

lemma tail_id (S : Run D K (i + 1)) : (Run.Hom.id S).tail = Run.Hom.id S.tail := rfl

lemma ptail_id {S : Run D K (i + 1)} (P : Prefix S) : (Prefix.Hom.id P).tail = Prefix.Hom.id P.tail :=
  rfl

/-- **Identities go to identities.** -/
theorem commonMapAux_id (i : ℕ) : ∀ (R : Run D K i) (P1 P2 : Prefix R) (s1 : P1.IsStrong)
    (s2 : P2.IsStrong) (l : ℕ) (h : l ≤ i),
    (commonMapAux i (Run.Hom.id R) (Prefix.Hom.id P1) (Prefix.Hom.id P2) s1 s2 s1 s2).m.c l h =
      𝟙 _ := by
  induction i with
  | zero => intro R P1 P2 s1 s2 l h; rfl
  | succ j ih =>
    intro R P1 P2 s1 s2 l h
    match l, h with
    | 0, _ =>
      change (stHom _ _ _ _).stMap = 𝟙 _
      have e : stHom (Run.Hom.id R) (Prefix.Hom.id P1) (Prefix.Hom.id P2)
          (commonMapAux j (Run.Hom.id R).tail (Prefix.Hom.id P1).tail (Prefix.Hom.id P2).tail
            s1.tail s2.tail s1.tail s2.tail) (s1 := s1) (s2 := s2) (t1 := s1) (t2 := s2) =
          StIn.Hom.id _ :=
        StIn.Hom.ext' rfl rfl (ih R.tail P1.tail P2.tail s1.tail s2.tail 0 (Nat.zero_le _))
          rfl rfl rfl rfl
      exact (congrArg StIn.Hom.stMap e).trans (StIn.stMap_id _)
    | l + 1, h => exact ih R.tail P1.tail P2.tail s1.tail s2.tail l (Nat.le_of_succ_le_succ h)

theorem commonMap_id (R : Run D K i) (P1 P2 : Prefix R) (s1 : P1.IsStrong) (s2 : P2.IsStrong)
    (l : ℕ) (h : l ≤ i) :
    (commonMap (Run.Hom.id R) (Prefix.Hom.id P1) (Prefix.Hom.id P2) s1 s2 s1 s2).m.c l h = 𝟙 _ :=
  commonMapAux_id i R P1 P2 s1 s2 l h

/-- **Composites go to composites.** -/
theorem commonMapAux_comp (i : ℕ) : ∀ {R R' R'' : Run D K i} (φ : Run.Hom R R')
    (φ' : Run.Hom R' R'') {P1 P2 : Prefix R} {Q1 Q2 : Prefix R'} {W1 W2 : Prefix R''}
    (ψ1 : Prefix.Hom φ P1 Q1) (ψ2 : Prefix.Hom φ P2 Q2) (ψ1' : Prefix.Hom φ' Q1 W1)
    (ψ2' : Prefix.Hom φ' Q2 W2) (s1 : P1.IsStrong) (s2 : P2.IsStrong) (t1 : Q1.IsStrong)
    (t2 : Q2.IsStrong) (w1 : W1.IsStrong) (w2 : W2.IsStrong) (l : ℕ) (h : l ≤ i),
    (commonMapAux i (φ.comp φ') (ψ1.comp ψ1') (ψ2.comp ψ2') s1 s2 w1 w2).m.c l h =
      (commonMapAux i φ ψ1 ψ2 s1 s2 t1 t2).m.c l h ≫
        (commonMapAux i φ' ψ1' ψ2' t1 t2 w1 w2).m.c l h := by
  induction i with
  | zero => intros; rfl
  | succ j ih =>
    intro R R' R'' φ φ' P1 P2 Q1 Q2 W1 W2 ψ1 ψ2 ψ1' ψ2' s1 s2 t1 t2 w1 w2 l h
    match l, h with
    | 0, _ =>
      change (stHom _ _ _ _).stMap = (stHom _ _ _ _).stMap ≫ (stHom _ _ _ _).stMap
      refine Eq.trans (congrArg StIn.Hom.stMap ?_) (StIn.stMap_comp _ _)
      exact StIn.Hom.ext' rfl rfl
        (ih φ.tail φ'.tail ψ1.tail ψ2.tail ψ1'.tail ψ2'.tail s1.tail s2.tail t1.tail t2.tail
          w1.tail w2.tail 0 (Nat.zero_le _)) rfl rfl rfl rfl
    | l + 1, h =>
      exact ih φ.tail φ'.tail ψ1.tail ψ2.tail ψ1'.tail ψ2'.tail s1.tail s2.tail t1.tail t2.tail
        w1.tail w2.tail l (Nat.le_of_succ_le_succ h)

theorem commonMap_comp {R'' : Run D K i} (φ : Run.Hom R R') (φ' : Run.Hom R' R'')
    {P1 P2 : Prefix R} {Q1 Q2 : Prefix R'} {W1 W2 : Prefix R''}
    (ψ1 : Prefix.Hom φ P1 Q1) (ψ2 : Prefix.Hom φ P2 Q2) (ψ1' : Prefix.Hom φ' Q1 W1)
    (ψ2' : Prefix.Hom φ' Q2 W2) (s1 : P1.IsStrong) (s2 : P2.IsStrong) (t1 : Q1.IsStrong)
    (t2 : Q2.IsStrong) (w1 : W1.IsStrong) (w2 : W2.IsStrong) (l : ℕ) (h : l ≤ i) :
    (commonMap (φ.comp φ') (ψ1.comp ψ1') (ψ2.comp ψ2') s1 s2 w1 w2).m.c l h =
      (commonMap φ ψ1 ψ2 s1 s2 t1 t2).m.c l h ≫ (commonMap φ' ψ1' ψ2' t1 t2 w1 w2).m.c l h :=
  commonMapAux_comp i φ φ' ψ1 ψ2 ψ1' ψ2' s1 s2 t1 t2 w1 w2 l h

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix
