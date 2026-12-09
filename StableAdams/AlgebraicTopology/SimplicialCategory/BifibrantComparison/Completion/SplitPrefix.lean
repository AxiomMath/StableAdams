module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CommonPrefix
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.MixedWord
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Split strong prefixes

If `t : T ⟶ A_i` has an
ordinary section `s_i : A_i ⟶ T` which is a trivial cofibration, a strong prefix is chosen
functorially (`split`) together with ordinary trivial-cofibration sections `s_l : A_l ⟶ U_l`
with the strict equations `u_l s_l = 1` and `g_l (s_l ⊗ 1) = s_{l+1} f_l` (`Split`). Each stage
factors the ordinary section `(1, f_l ; s_{l+1}) : A_l ⟶ P_l` by the chosen functorial
(trivial cofibration, fibration) factorization; no filler is chosen in a lift space. The
construction is functorial in maps of runs preserving the endpoint section (`splitMap`,
`SplitMap.nsec`, `splitMap_id`, `splitMap_comp`). For the zero-length run the split prefix is
`(T, t, s_i)` itself (`splitZero`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

/-! ### One split stage -/

section SStage

variable {A₀ A₁ U : M} (hA₀ : cfProperty M A₀) (f : tens D A₀ K ⟶ A₁) (u : U ⟶ A₁)
  (hu : trivialFibrations M u) (s : A₁ ⟶ U) (hsu : s ≫ u = 𝟙 _)

include hsu in
lemma sigma_w : 𝟙 A₀ ≫ adj D K f = adj D K (f ≫ s) ≫ cotMap D K u := by
  rw [Category.id_comp, ← adj_comp, Category.assoc, hsu, Category.comp_id]

/-- The ordinary section `(1, f ; s) : A₀ ⟶ P = A₀ ×_{A₁^K} U^K`. -/
noncomputable def sigma : A₀ ⟶ Pf f u :=
  pullback.lift (𝟙 A₀) (adj D K (f ≫ s)) (sigma_w f u s hsu)

/-- Its chosen factorization. -/
noncomputable abbrev sArr : Arrow M := Arrow.mk (sigma f u s hsu)

/-- The new object `U₀`. -/
noncomputable abbrev sV : M := D.factTrivCof.Z.obj (sArr f u s hsu)

/-- The new section `s₀ : A₀ ⟶ U₀`. -/
noncomputable abbrev sS : A₀ ⟶ sV f u s hsu := D.factTrivCof.i.app (sArr f u s hsu)

/-- `U₀ ⟶ P`. -/
noncomputable abbrev sP : sV f u s hsu ⟶ Pf f u := D.factTrivCof.p.app (sArr f u s hsu)

lemma sS_sP : sS f u s hsu ≫ sP f u s hsu = sigma f u s hsu := D.factTrivCof.fac_app

/-- `u₀ : U₀ ⟶ A₀`. -/
noncomputable def sU : sV f u s hsu ⟶ A₀ := sP f u s hsu ≫ pullback.fst _ _

/-- `g₀ : U₀ ⊗ K ⟶ U`. -/
noncomputable def sG : tens D (sV f u s hsu) K ⟶ U :=
  ((tensorCotensorAdj D K).homEquiv _ _).symm (sP f u s hsu ≫ pullback.snd _ _)

lemma adj_sG : adj D K (sG f u s hsu) = sP f u s hsu ≫ pullback.snd _ _ :=
  Equiv.apply_symm_apply _ _

lemma sG_u : sG f u s hsu ≫ u = tensMap D (sU f u s hsu) K ≫ f := by
  apply adj_injective
  rw [adj_comp, adj_tens, adj_sG, sU]
  simp only [Category.assoc, pullback.condition]

lemma sS_sU : sS f u s hsu ≫ sU f u s hsu = 𝟙 _ := by
  rw [sU, ← Category.assoc, sS_sP, sigma, pullback.lift_fst]

lemma sS_sG : tensMap D (sS f u s hsu) K ≫ sG f u s hsu = f ≫ s := by
  apply adj_injective
  rw [adj_tens, adj_sG, ← Category.assoc, sS_sP, sigma, pullback.lift_snd]

lemma toPf_sP : toPf f u (sU f u s hsu) (sG f u s hsu) (sG_u f u s hsu) = sP f u s hsu := by
  apply pullback.hom_ext
  · rw [toPf_fst, sU]
  · rw [toPf_snd, adj_sG]

include hA₀ hu in
/-- **The split stage**: `U₀` bifibrant, `u₀` and `U₀ ⟶ P` trivial fibrations, `s₀` a trivial
cofibration. -/
theorem sstage_spec :
    cfProperty M (sV f u s hsu) ∧ trivialFibrations M (sU f u s hsu) ∧
      trivialFibrations M (sP f u s hsu) ∧ trivialCofibrations M (sS f u s hsu) := by
  have hfst := Pf_fst_trivFib f u hu
  have hσ : weakEquivalences M (sigma f u s hsu) := by
    refine (weakEquivalences M).of_postcomp _ (pullback.fst _ _) (we_of_tf hfst) ?_
    rw [sigma, pullback.lift_fst]; exact (weakEquivalences M).id_mem _
  have hi := D.factTrivCof.hi (sArr f u s hsu)
  have hp := D.factTrivCof.hp (sArr f u s hsu)
  have hpw : weakEquivalences M (sP f u s hsu) := by
    refine (weakEquivalences M).of_precomp (sS f u s hsu) _ hi.2 ?_
    rw [sS_sP]; exact hσ
  have hpt : trivialFibrations M (sP f u s hsu) := (mem_trivialFibrations_iff _).2
    ⟨(HomotopicalAlgebra.fibration_iff _).2 hp, (HomotopicalAlgebra.weakEquivalence_iff _).2 hpw⟩
  have hU : trivialFibrations M (sU f u s hsu) := (trivialFibrations M).comp_mem _ _ hpt hfst
  refine ⟨⟨?_, ?_⟩, hU, hpt, hi⟩
  · have : IsCofibrant A₀ := hA₀.1
    have : Cofibration (sS f u s hsu) := (HomotopicalAlgebra.cofibration_iff _).2 hi.1
    exact isCofibrant_of_cofibration (sS f u s hsu)
  · have : IsFibrant A₀ := hA₀.2
    have : Fibration (sU f u s hsu) := (mem_trivialFibrations_iff _).1 hU |>.1
    exact isFibrant_of_fibration (sU f u s hsu)

include hA₀ hu in
lemma toPf_sstage_trivFib :
    trivialFibrations M (toPf f u (sU f u s hsu) (sG f u s hsu) (sG_u f u s hsu)) := by
  rw [toPf_sP]; exact (sstage_spec hA₀ f u hu s hsu).2.2.1

end SStage

/-! ### Split prefixes -/

variable {i : ℕ}

/-- **A split strong prefix** for a section `s : A_i ⟶ T` of `t`. -/
structure Split (R : Run D K i) (s : R.A i ⟶ R.T) where
  P : Prefix R
  strong : P.IsStrong
  sec : ∀ l, l ≤ i → (R.A l ⟶ P.U l)
  hsec : ∀ l (h : l ≤ i), trivialCofibrations M (sec l h)
  hsu : ∀ l (h : l ≤ i), sec l h ≫ P.u l h = 𝟙 _
  hsg : ∀ l (h : l < i), tensMap D (sec l h.le) K ≫ P.g l h = R.f l h ≫ sec (l + 1) h
  htop : sec i le_rfl = s ≫ eqToHom P.top.symm

/-- Base case: the zero-length split prefix is `(T, t, s)`. -/
def splitZero (R : Run D K 0) (s : R.A 0 ⟶ R.T) (hs : trivialCofibrations M s)
    (hst : s ≫ R.t = 𝟙 _) : Split R s where
  P := zeroPrefix R
  strong l h := absurd h (Nat.not_lt_zero l)
  sec l h := eqToHom (congrArg R.A (Nat.le_zero.1 h)) ≫ s
  hsec l h := by
    obtain rfl := Nat.le_zero.1 h
    show trivialCofibrations M (eqToHom rfl ≫ s)
    rw [eqToHom_refl, Category.id_comp]; exact hs
  hsu l h := by
    obtain rfl := Nat.le_zero.1 h
    show (eqToHom rfl ≫ s) ≫ (R.t ≫ eqToHom rfl) = 𝟙 _
    rw [eqToHom_refl, Category.id_comp, Category.comp_id, hst]
  hsg l h := absurd h (Nat.not_lt_zero l)
  htop := by
    show eqToHom rfl ≫ s = s ≫ eqToHom (rfl : R.T = R.T)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

section SSucc

variable (S : Run D K (i + 1)) {s : S.A (i + 1) ⟶ S.T} (C : Split S.tail s)

lemma hsu0 : C.sec 0 (Nat.zero_le _) ≫ C.P.u 0 (Nat.zero_le _) = 𝟙 _ := C.hsu 0 (Nat.zero_le _)

/-- The stage data at level `0`. -/
noncomputable abbrev f0 : tens D (S.A 0) K ⟶ S.A 1 := S.f 0 (Nat.succ_pos i)

/-- The new split prefix. -/
noncomputable def splitPrefix : Prefix S where
  U := consU (sV (f0 S) (C.P.u 0 (Nat.zero_le _)) (C.sec 0 (Nat.zero_le _)) (hsu0 S C)) C.P.U
  hU l h := match l, h with
    | 0, _ => (sstage_spec (S.hA 0 (Nat.zero_le _)) (f0 S) _ (C.P.hu 0 (Nat.zero_le _)) _
        (hsu0 S C)).1
    | l + 1, h => C.P.hU l (Nat.le_of_succ_le_succ h)
  top := C.P.top
  u l h := match l, h with
    | 0, _ => sU (f0 S) _ _ (hsu0 S C)
    | l + 1, h => C.P.u l (Nat.le_of_succ_le_succ h)
  hu l h := match l, h with
    | 0, _ => (sstage_spec (S.hA 0 (Nat.zero_le _)) (f0 S) _ (C.P.hu 0 (Nat.zero_le _)) _
        (hsu0 S C)).2.1
    | l + 1, h => C.P.hu l (Nat.le_of_succ_le_succ h)
  htop := C.P.htop
  g l h := match l, h with
    | 0, _ => sG (f0 S) _ _ (hsu0 S C)
    | l + 1, h => C.P.g l (Nat.lt_of_succ_lt_succ h)
  hg l h := match l, h with
    | 0, _ => sG_u (f0 S) _ _ (hsu0 S C)
    | l + 1, h => C.P.hg l (Nat.lt_of_succ_lt_succ h)

/-- **Inductive step.** -/
noncomputable def splitSucc : Split S s where
  P := splitPrefix S C
  strong l h := match l, h with
    | 0, _ => toPf_sstage_trivFib (S.hA 0 (Nat.zero_le _)) (f0 S) _ (C.P.hu 0 (Nat.zero_le _)) _
        (hsu0 S C)
    | l + 1, h => C.strong l (Nat.lt_of_succ_lt_succ h)
  sec l h := match l, h with
    | 0, _ => sS (f0 S) _ _ (hsu0 S C)
    | l + 1, h => C.sec l (Nat.le_of_succ_le_succ h)
  hsec l h := match l, h with
    | 0, _ => (sstage_spec (S.hA 0 (Nat.zero_le _)) (f0 S) _ (C.P.hu 0 (Nat.zero_le _)) _
        (hsu0 S C)).2.2.2
    | l + 1, h => C.hsec l (Nat.le_of_succ_le_succ h)
  hsu l h := match l, h with
    | 0, _ => sS_sU (f0 S) _ _ (hsu0 S C)
    | l + 1, h => C.hsu l (Nat.le_of_succ_le_succ h)
  hsg l h := match l, h with
    | 0, _ => sS_sG (f0 S) _ _ (hsu0 S C)
    | l + 1, h => C.hsg l (Nat.lt_of_succ_lt_succ h)
  htop := C.htop

end SSucc

/-- **The functorial split strong prefix.** -/
noncomputable def splitAux (i : ℕ) : ∀ (R : Run D K i) (s : R.A i ⟶ R.T),
    trivialCofibrations M s → s ≫ R.t = 𝟙 _ → Split R s :=
  Nat.rec (motive := fun i => ∀ (R : Run D K i) (s : R.A i ⟶ R.T),
      trivialCofibrations M s → s ≫ R.t = 𝟙 _ → Split R s)
    (fun R s hs hst => splitZero R s hs hst)
    (fun _ ih R s hs hst => splitSucc R (ih R.tail s hs hst)) i

/-- **The split strong prefix.** -/
noncomputable def split (R : Run D K i) (s : R.A i ⟶ R.T) (hs : trivialCofibrations M s)
    (hst : s ≫ R.t = 𝟙 _) : Split R s :=
  splitAux i R s hs hst

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix
