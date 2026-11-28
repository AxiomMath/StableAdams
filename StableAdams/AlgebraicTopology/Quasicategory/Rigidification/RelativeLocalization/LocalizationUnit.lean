module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizedCubeFiltration
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.SelfLocalization
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FatWedge
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CellularComparison
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizedAttachingInjective
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LetterFreeUnit
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The total localization unit of `(𝔖K, 𝔖L)` and of `(𝔖K_W, 𝔖L')`

The cube filtrations of `𝔖K(x, y)` (`FB`) and of `S(𝔖K, 𝔖L)(x, y)` (`FS`) have the same cells;
`ℓ` is compatible with them (`βH_φS`), is the identity on the cubes and is `ℓ : HV ⟶ HVS` on the
letter-free factors (`ellV`). The cellular comparison (`cellular_weak`) gives:

* `βH_weak`, `βH_res_weak`: the comparison of the attaching data is weak, and hence so is
  `ℓ : 𝔖K(x, y) ⟶ S(𝔖K, 𝔖L)(x, y)` (`ellH_weak`), if `ellV` is weak;
* **`lFun_markL_weak_of`**: for every monomorphism `i : L ⟶ K` bijective on vertices such that
  `ℓ : 𝔖L ⥤ S(𝔖L, 𝔖L)` is homwise weak, the total localization `ℓ : 𝔖K ⥤ S(𝔖K, 𝔖L)` is homwise
  weak (Dwyer–Kan Proposition 10.4 for the free pair `𝔖L ⊆ 𝔖K` with `π₀ 𝔖L` a groupoid);
* **`ell_markK_weak`**: statement (2b), `∀ a b : 𝔖K_W, ℓ_{markK}(a, b)` weak, for every category
  `X` and multiplicative `W`.
-/

open CategoryTheory Limits Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
  StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization StableAdams.SectionedFibrationClassification.ProdWeak
  StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison

variable {K L : SSet.{u}} (i : L ⟶ K) [Mono i]
  (hs : Function.Surjective (i.app (op (SimplexCategory.mk 0))))

section Comparison

variable (hV : ∀ x y : KV K, SSetW.IsWeakEquivalence (ellV i hs x y))

include hV in
/-- The comparison of the products is weak. -/
theorem βH_weak : ∀ (x y : KV K) (α : List (Cell i)), SSetW.IsWeakEquivalence (βH i hs x y α)
  | x, y, [] => hV x y
  | x, y, c :: α =>
    weq_tensorHom _ _ (βH_weak x c.s0 α)
      (weq_tensorHom _ _ (SSetW.isWeakEquivalence_id _) (hV c.s1 y))

lemma res_id_weak {X : SSet.{u}} (Q : X.Subcomplex) (h : Q ≤ Q.preimage (𝟙 X)) :
    SSetW.IsWeakEquivalence (res (𝟙 X) Q Q h) := by
  have : res (𝟙 X) Q Q h = 𝟙 _ := by
    rw [← cancel_mono Q.ι, res_ι]
    rfl
  rw [this]
  exact SSetW.isWeakEquivalence_id _

include hV in
/-- The comparison of the boundary parts is weak. -/
theorem βH_res_weak : ∀ (x y : KV K) (α : List (Cell i)),
    SSetW.IsWeakEquivalence (res (βH i hs x y α) (QB i x y α) (QS i hs x y α) (QB_le_QS i hs x y α))
  | x, y, [] => weak_res_bot _ _
  | x, y, c :: α => by
    have hbd : c.bd ≤ c.bd.preimage (𝟙 c.Cub) := fun _ _ h => h
    have hbot : (⊥ : (HV i c.s1 y : SSet.{u}).Subcomplex) ≤
        (⊥ : (HVS i hs c.s1 y : SSet.{u}).Subcomplex).preimage (ellV i hs c.s1 y) :=
      fun _ _ h => h.elim
    have wT := unionProd_weak (𝟙 c.Cub) (ellV i hs c.s1 y) hbd hbot
      (SSetW.isWeakEquivalence_id _) (hV c.s1 y) (res_id_weak _ hbd) (weak_res_bot _ hbot)
    exact unionProd_weak (βH i hs x c.s0 α) (𝟙 c.Cub ⊗ₘ ellV i hs c.s1 y)
      (QB_le_QS i hs x c.s0 α) (unionProd_le _ _ hbd hbot) (βH_weak i hs hV x c.s0 α)
      (weq_tensorHom _ _ (SSetW.isWeakEquivalence_id _) (hV c.s1 y))
      (βH_res_weak x c.s0 α) wT

lemma simplex_op (n : SimplexCategoryᵒᵖ) : ∃ q : ℕ, n = op (SimplexCategory.mk q) :=
  ⟨n.unop.len, rfl⟩

include hV in
/-- **`ℓ : 𝔖K(x, y) ⟶ S(𝔖K, 𝔖L)(x, y)` is weak** (cellular comparison of the cube
filtrations). -/
theorem ellH_weak (x y : KV K) : SSetW.IsWeakEquivalence (ellH i hs x y) := by
  refine cellular_weak (ellH i hs x y) (FB i x y) (FS i hs x y) (FB_mono i x y) (FS_mono i hs x y)
    (FB_top i x y) (FS_top i hs x y) (FB_zero i x y) (FS_zero i hs x y) ?_
    (fun d => {α : List (Cell i) // sumM i α = d}) (fun _ α => PrB i x y α.1)
    (fun _ α => PrS i hs x y α.1) (fun _ α => QB i x y α.1) (fun _ α => QS i hs x y α.1)
    (fun _ α => φB i x y α.1) (fun _ α => φS i hs x y α.1) (fun _ α => βH i hs x y α.1)
    (fun _ α => βH_φS i hs x y α.1) (fun _ α => QB_le_QS i hs x y α.1)
    (fun _ α => βH_weak i hs hV x y α.1) (fun _ α => βH_res_weak i hs hV x y α.1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro d n f hf
    obtain ⟨q, rfl⟩ := simplex_op n
    change μH i hs ((ellH i hs x y).app _ f) < d
    rw [μH_ell]
    exact hf
  · rintro d ⟨α, rfl⟩ n _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := simplex_op n
    exact lt_of_le_of_lt (muL_φB_le i x y α p).1 (Nat.lt_succ_self _)
  · rintro d ⟨α, rfl⟩ n _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := simplex_op n
    exact lt_of_le_of_lt (muS_φS_le i hs x y α p).1 (Nat.lt_succ_self _)
  · intro d n s hs'
    obtain ⟨q, rfl⟩ := simplex_op n
    obtain ⟨α, p, hp, hsum⟩ := cover_B' i s
    rcases Nat.lt_or_ge (muL i (nfh s)) d with h | h
    · exact Or.inl h
    · have h' : muL i (nfh s) < d + 1 := hs'
      exact Or.inr ⟨⟨α, by omega⟩, p, hp⟩
  · intro d n s hs'
    obtain ⟨q, rfl⟩ := simplex_op n
    obtain ⟨α, p, hp, hsum⟩ := cover_S' i hs s
    rcases Nat.lt_or_ge (μH i hs s) d with h | h
    · exact Or.inl h
    · have h' : μH i hs s < d + 1 := hs'
      exact Or.inr ⟨⟨α, by omega⟩, p, hp⟩
  · rintro d ⟨α, rfl⟩ n p
    obtain ⟨q, rfl⟩ := simplex_op n
    exact (muL_φB_le i x y α p).2.symm
  · rintro d ⟨α, rfl⟩ n p
    obtain ⟨q, rfl⟩ := simplex_op n
    exact (muS_φS_le i hs x y α p).2.symm
  · rintro d ⟨α, hα⟩ ⟨α', hα'⟩ n p p' hp hp' h
    obtain ⟨q, rfl⟩ := simplex_op n
    obtain ⟨e, he⟩ := inj_B i x y α α' p p' hp hp' h
    subst e
    exact ⟨rfl, he⟩
  · rintro d ⟨α, hα⟩ ⟨α', hα'⟩ n p p' hp hp' h
    obtain ⟨q, rfl⟩ := simplex_op n
    obtain ⟨e, he⟩ := inj_S i hs x y α α' p p' hp hp' h
    subst e
    exact ⟨rfl, he⟩

end Comparison

/-- **Dwyer–Kan Proposition 10.4 for rigidification pairs**: for a monomorphism `i : L ⟶ K`
bijective on vertices such that `ℓ : 𝔖L ⥤ S(𝔖L, 𝔖L)` is homwise weak, the total localization
`ℓ : 𝔖K ⥤ S(𝔖K, 𝔖L)` is homwise weak. -/
theorem lFun_markL_weak_of
    (hL : ∀ x y : RigS L, SSetW.IsWeakEquivalence ((lFun (allMark L)).map x y)) (x y : RigS K) :
    SSetW.IsWeakEquivalence ((lFun (markL i hs)).map x y) :=
  ellH_weak i hs (ellV_weak_of hs hL) (dv (q := 0) x) (dv (q := 0) y)

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **Statement (2b)**: `ℓ : 𝔖K_W ⥤ S(𝔖K_W, 𝔖L')` is homwise weak. -/
theorem ell_markK_weak (a b : RigS (KW X W)) :
    SSetW.IsWeakEquivalence ((lFun (markK X W)).map a b) :=
  lFun_markL_weak_of (iL X W) (lw_surj0 X W) (lFun_allMarkLW_weak X W) a b

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
