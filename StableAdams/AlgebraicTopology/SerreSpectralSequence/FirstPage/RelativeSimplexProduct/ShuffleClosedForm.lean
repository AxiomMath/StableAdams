module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Shuffle
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The closed form of the shuffle chain

A `(p, q)`-shuffle is encoded by the set `S ⊆ {0, …, n - 1}` (`n = p + q`, `#S = p`) of the
positions `μ₁ < ⋯ < μ_p` at which the first coordinate advances; its complement is
`ν₁ < ⋯ < ν_q`.

* `cntBelow T k`: the number of elements of `T` below `k`.
* `shufInv S`: the number of pairs `(i, j)` with `i ∈ S`, `j ∉ S`, `j < i` (the inversions of the
  shuffle permutation `(μ₁, …, μ_p, ν₁, …, ν_q)`).
* `shufDegL p S : ⦋n⦌ ⟶ ⦋p⦌`, `shufDegR q S : ⦋n⦌ ⟶ ⦋q⦌`: the surjections `k ↦ #{μ_i < k}` and
  `k ↦ #{ν_j < k}`; `shufSimplex p q S = (s_ν ι_p, s_μ ι_q) ∈ (Δ[p] × Δ[q])_n`, the lattice path
  whose `k`-th step is in the first coordinate iff `k ∈ S`.
* `shufSum R p q = Σ_S (-1)^{shufInv S} (s_ν ι_p, s_μ ι_q)`: the standard Eilenberg–Zilber shuffle
  `∇(ι_p ⊗ ι_q)`.
* `shufGen_eq_shufSum`: **the cone-recursive shuffle chain is the standard signed shuffle sum**
  (no extra global sign).
* `shufΔ_uchain_eq_sum`: the Δ-first shuffle of a simplex `s` of `F` is the
  textbook `∇(ι_a ⊗ s) = Σ_S (-1)^{shufInv S} (s_ν ι_a, s_μ s)`.
-/

open CategoryTheory Limits Opposite MonoidalCategory

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

open SSet

section ShuffleCombinatorics

/-- The number of elements of `T ⊆ Fin n` that are `< k`. -/
def cntBelow {n : ℕ} (T : Finset (Fin n)) (k : ℕ) : ℕ :=
  ∑ i : Fin n, if i ∈ T ∧ (i : ℕ) < k then 1 else 0

/-- The restriction of `T ⊆ Fin (n + 1)` to `Fin n` (along `castSucc`). -/
noncomputable def restr {n : ℕ} (T : Finset (Fin (n + 1))) : Finset (Fin n) :=
  T.preimage Fin.castSucc (Fin.castSucc_injective n).injOn

@[simp]
theorem mem_restr {n : ℕ} (T : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ restr T ↔ i.castSucc ∈ T := Finset.mem_preimage

theorem restr_compl {n : ℕ} (T : Finset (Fin (n + 1))) : restr Tᶜ = (restr T)ᶜ := by
  ext i; simp

theorem cntBelow_succ {n : ℕ} (T : Finset (Fin (n + 1))) (k : ℕ) :
    cntBelow T k = cntBelow (restr T) k + if Fin.last n ∈ T ∧ n < k then 1 else 0 := by
  rw [cntBelow, Fin.sum_univ_castSucc]
  simp [cntBelow]

theorem cntBelow_mono {n : ℕ} (T : Finset (Fin n)) {i j : ℕ} (h : i ≤ j) :
    cntBelow T i ≤ cntBelow T j :=
  Finset.sum_le_sum fun x _ => by
    split_ifs with h1 h2 <;> first | omega | exact absurd ⟨h1.1, lt_of_lt_of_le h1.2 h⟩ h2

theorem cntBelow_of_le {n : ℕ} (T : Finset (Fin n)) {k : ℕ} (h : n ≤ k) :
    cntBelow T k = T.card := by
  rw [cntBelow, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  omega

theorem cntBelow_le_card {n : ℕ} (T : Finset (Fin n)) (k : ℕ) : cntBelow T k ≤ T.card := by
  rw [← cntBelow_of_le T (le_max_left n k)]
  exact cntBelow_mono T (le_max_right n k)

theorem cntBelow_add_compl {n : ℕ} (T : Finset (Fin n)) {k : ℕ} (h : k ≤ n) :
    cntBelow T k + cntBelow Tᶜ k = k := by
  induction n generalizing k with
  | zero => simp [cntBelow]; omega
  | succ n ih =>
    rw [cntBelow_succ, cntBelow_succ, restr_compl]
    by_cases hk : k ≤ n
    · have := ih (restr T) hk
      simp only [Finset.mem_compl]
      split_ifs <;> omega
    · have hk' : k = n + 1 := by omega
      subst hk'
      rw [cntBelow_of_le _ (by omega : n ≤ n + 1), cntBelow_of_le _ (by omega : n ≤ n + 1),
        Finset.card_compl, Fintype.card_fin]
      have := (Finset.card_le_univ (restr T)).trans_eq (Fintype.card_fin n)
      simp only [Finset.mem_compl, lt_add_iff_pos_right, Nat.lt_one_iff, and_true]
      split_ifs <;> omega

/-- The number of inversions of the shuffle `S`: pairs `i ∈ S`, `j ∉ S` with `j < i`. -/
def shufInv {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i : Fin n, if i ∈ S then cntBelow Sᶜ i else 0

theorem shufInv_succ {n : ℕ} (S : Finset (Fin (n + 1))) :
    shufInv S = shufInv (restr S) +
      if Fin.last n ∈ S then (restr S)ᶜ.card else 0 := by
  rw [shufInv, Fin.sum_univ_castSucc]
  congr 1
  · rw [shufInv]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mem_restr]
    split_ifs
    · rw [cntBelow_succ, restr_compl, Fin.val_castSucc,
        ite_eq_right_iff.2 (fun h => absurd h.2 (by omega)), add_zero]
    · rfl
  · split_ifs
    · rw [cntBelow_succ, restr_compl, Fin.val_last, cntBelow_of_le _ le_rfl,
        ite_eq_right_iff.2 (fun h => absurd h.2 (lt_irrefl n)), add_zero]
    · rfl

end ShuffleCombinatorics

section ShuffleSum

/-- `S ⊆ Fin n` viewed in `Fin (n + 1)`, together with `S ∪ {n}`: the two kinds of subsets of
`Fin (n + 1)`. -/
noncomputable def finsetSnocEquiv (n : ℕ) : Finset (Fin n) ⊕ Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun := Sum.elim (fun S => S.map Fin.castSuccEmb)
    (fun S => insert (Fin.last n) (S.map Fin.castSuccEmb))
  invFun T := if Fin.last n ∈ T then Sum.inr (restr T) else Sum.inl (restr T)
  left_inv := by
    rintro (S | S)
    · have : Fin.last n ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      simp only [Sum.elim_inl, this, ite_false]
      congr 1; ext i; simp
    · simp only [Sum.elim_inr, Finset.mem_insert_self, ite_true]
      congr 1; ext i; simp [Fin.castSucc_ne_last]
  right_inv T := by
    by_cases hT : Fin.last n ∈ T
    · simp only [hT, ite_true, Sum.elim_inr]
      ext x
      induction x using Fin.lastCases with
      | last => simp [hT]
      | cast x => simp [(Fin.castSucc_ne_last x)]
    · simp only [hT, ite_false, Sum.elim_inl]
      ext x
      induction x using Fin.lastCases with
      | last => simp [hT, Fin.castSucc_ne_last]
      | cast x => simp

theorem sum_finset_fin_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Finset (Fin (n + 1)) → M) :
    ∑ T, f T = (∑ S : Finset (Fin n), f (S.map Fin.castSuccEmb)) +
      ∑ S : Finset (Fin n), f (insert (Fin.last n) (S.map Fin.castSuccEmb)) := by
  rw [← (finsetSnocEquiv n).sum_comp, Fintype.sum_sum_type]
  rfl

theorem last_notMem_map {n : ℕ} (S : Finset (Fin n)) : Fin.last n ∉ S.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

theorem restr_map {n : ℕ} (S : Finset (Fin n)) : restr (S.map Fin.castSuccEmb) = S := by
  ext i; simp

theorem restr_insert_last_map {n : ℕ} (S : Finset (Fin n)) :
    restr (insert (Fin.last n) (S.map Fin.castSuccEmb)) = S := by
  ext i; simp [Fin.castSucc_ne_last]

theorem card_insert_last_map {n : ℕ} (S : Finset (Fin n)) :
    (insert (Fin.last n) (S.map Fin.castSuccEmb)).card = S.card + 1 := by
  rw [Finset.card_insert_of_notMem (last_notMem_map S), Finset.card_map]

theorem shufInv_map {n : ℕ} (S : Finset (Fin n)) : shufInv (S.map Fin.castSuccEmb) = shufInv S := by
  rw [shufInv_succ, restr_map, ite_eq_right (last_notMem_map S), add_zero]

theorem shufInv_insert_last_map {n : ℕ} (S : Finset (Fin n)) :
    shufInv (insert (Fin.last n) (S.map Fin.castSuccEmb)) = shufInv S + Sᶜ.card := by
  rw [shufInv_succ, restr_insert_last_map, ite_eq_left (Finset.mem_insert_self _ _)]

end ShuffleSum

section ShuffleSimplex

/-- The monotone map `k ↦ min (#{i ∈ T | i < k}) m`. -/
def pathHom (n m : ℕ) {n' : ℕ} (T : Finset (Fin n')) : Fin (n + 1) →o Fin (m + 1) where
  toFun k := ⟨min (cntBelow T k) m, by omega⟩
  monotone' i j h := Fin.le_iff_val_le_val.2
    (min_le_min_right m (cntBelow_mono T (Fin.le_iff_val_le_val.1 h)))

@[simp]
theorem val_pathHom (n m : ℕ) {n' : ℕ} (T : Finset (Fin n')) (k : Fin (n + 1)) :
    (pathHom n m T k : ℕ) = min (cntBelow T k) m := rfl

/-- The surjection `σ_ν : ⦋n⦌ ⟶ ⦋p⦌`, `k ↦ #{i ∈ S | i < k}` (the composite of the codegeneracies
at the positions `ν_j ∉ S`). -/
def shufDegL (p : ℕ) {n : ℕ} (S : Finset (Fin n)) : ⦋n⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.mkHom (pathHom n p S)

/-- The surjection `σ_μ : ⦋n⦌ ⟶ ⦋q⦌`, `k ↦ #{i ∉ S | i < k}` (the composite of the codegeneracies
at the positions `μ_i ∈ S`). -/
def shufDegR (q : ℕ) {n : ℕ} (S : Finset (Fin n)) : ⦋n⦌ ⟶ ⦋q⦌ :=
  SimplexCategory.mkHom (pathHom n q Sᶜ)

/-- **The shuffle simplex** `(s_ν ι_p, s_μ ι_q) ∈ (Δ[p] × Δ[q])_n` of the shuffle `S` (`μ = S`,
`ν = Sᶜ`): the lattice path from `(0, 0)` whose `k`-th step goes in the first coordinate iff
`k ∈ S`. -/
def shufSimplex (p q : ℕ) {n : ℕ} (S : Finset (Fin n)) : (Dpq.{u} p q) _⦋n⦌ :=
  (stdSimplex.objEquiv.symm (shufDegL p S), stdSimplex.objEquiv.symm (shufDegR q S))

theorem val_shufSimplex_fst (p q : ℕ) {n : ℕ} (S : Finset (Fin n)) (k : Fin (n + 1)) :
    ((shufSimplex.{u} p q S).1 k : ℕ) = min (cntBelow S k) p := rfl

theorem val_shufSimplex_snd (p q : ℕ) {n : ℕ} (S : Finset (Fin n)) (k : Fin (n + 1)) :
    ((shufSimplex.{u} p q S).2 k : ℕ) = min (cntBelow Sᶜ k) q := rfl

theorem coneD_fst {p q n : ℕ} (st : (Dpq.{u} p q) _⦋n⦌) : (coneD st).1 = coneSimplex st.1 := rfl

theorem coneD_snd {p q n : ℕ} (st : (Dpq.{u} p q) _⦋n⦌) : (coneD st).2 = coneSimplex st.2 := rfl

theorem biMap_app_fst {p p' q q' n : ℕ} (f : ⦋p'⦌ ⟶ ⦋p⦌) (g : ⦋q'⦌ ⟶ ⦋q⦌)
    (st : (Dpq.{u} p' q') _⦋n⦌) :
    ((diagFunctor.map (biMap.{u} f g)).app _ st).1 = (stdSimplex.map f).app _ st.1 := rfl

theorem biMap_app_snd {p p' q q' n : ℕ} (f : ⦋p'⦌ ⟶ ⦋p⦌) (g : ⦋q'⦌ ⟶ ⦋q⦌)
    (st : (Dpq.{u} p' q') _⦋n⦌) :
    ((diagFunctor.map (biMap.{u} f g)).app _ st).2 = (stdSimplex.map g).app _ st.2 := rfl

theorem δ_last_toOrderHom_apply {m : ℕ} (y : Fin (m + 1)) :
    (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom y = y.castSucc :=
  Fin.succAbove_last_apply y

/-- A path ending with a step in the first coordinate is the cone on `(δ_p × 1)` of the shorter
path. -/
theorem shufSimplex_insert_last {n p q : ℕ} (S : Finset (Fin n)) (hS : S.card = p)
    (h : p + q = n) :
    shufSimplex.{u} (p + 1) q (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
      coneD ((diagFunctor.map (biMap.{u} (SimplexCategory.δ (Fin.last (p + 1))) (𝟙 ⦋q⦌))).app _
        (shufSimplex p q S)) := by
  have hT := restr_insert_last_map S
  have hc := card_insert_last_map S
  set T := insert (Fin.last n) (S.map Fin.castSuccEmb)
  have hcc : Tᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, hc]; omega
  refine Dpq_ext ?_ ?_
  · ext j : 1
    rw [coneD_fst]
    induction j using Fin.lastCases with
    | last =>
      rw [coneSimplex_last]
      apply Fin.ext
      show min (cntBelow T (n + 1)) (p + 1) = p + 1
      rw [cntBelow_of_le _ le_rfl, hc, hS, min_self]
    | cast j =>
      rw [coneSimplex_castSucc, biMap_app_fst, stdSimplex_map_app_apply, δ_last_toOrderHom_apply]
      apply Fin.ext
      show min (cntBelow T j) (p + 1) = min (cntBelow S j) p
      rw [cntBelow_succ, hT, ite_eq_right_iff.2 (fun h => absurd h.2 (by omega)), add_zero]
      have := cntBelow_le_card S j
      omega
  · ext j : 1
    rw [coneD_snd]
    induction j using Fin.lastCases with
    | last =>
      rw [coneSimplex_last]
      apply Fin.ext
      show min (cntBelow Tᶜ (n + 1)) q = q
      rw [cntBelow_of_le _ le_rfl, hcc, min_self]
    | cast j =>
      rw [coneSimplex_castSucc, biMap_app_snd, stdSimplex_map_app_apply]
      apply Fin.ext
      show min (cntBelow Tᶜ j) q = min (cntBelow Sᶜ j) q
      rw [cntBelow_succ, restr_compl, hT,
        ite_eq_right_iff.2 (fun h => absurd h.2 (by omega)), add_zero]

/-- A path ending with a step in the second coordinate is the cone on `(1 × δ_q)` of the shorter
path. -/
theorem shufSimplex_map {n p q : ℕ} (S : Finset (Fin n)) (hS : S.card = p) (h : p + q = n) :
    shufSimplex.{u} p (q + 1) (S.map Fin.castSuccEmb) =
      coneD ((diagFunctor.map (biMap.{u} (𝟙 ⦋p⦌) (SimplexCategory.δ (Fin.last (q + 1))))).app _
        (shufSimplex p q S)) := by
  have hT := restr_map S
  have hl := last_notMem_map S
  have hc : (S.map Fin.castSuccEmb).card = p := by rw [Finset.card_map, hS]
  set T := S.map Fin.castSuccEmb
  have hcc : Tᶜ.card = q + 1 := by rw [Finset.card_compl, Fintype.card_fin, hc]; omega
  have hlc : Fin.last n ∈ Tᶜ := Finset.mem_compl.2 hl
  refine Dpq_ext ?_ ?_
  · ext j : 1
    rw [coneD_fst]
    induction j using Fin.lastCases with
    | last =>
      rw [coneSimplex_last]
      apply Fin.ext
      show min (cntBelow T (n + 1)) p = p
      rw [cntBelow_of_le _ le_rfl, hc, min_self]
    | cast j =>
      rw [coneSimplex_castSucc, biMap_app_fst, stdSimplex_map_app_apply]
      apply Fin.ext
      show min (cntBelow T j) p = min (cntBelow S j) p
      rw [cntBelow_succ, hT, ite_eq_right (fun h => hl h.1), add_zero]
  · ext j : 1
    rw [coneD_snd]
    induction j using Fin.lastCases with
    | last =>
      rw [coneSimplex_last]
      apply Fin.ext
      show min (cntBelow Tᶜ (n + 1)) (q + 1) = q + 1
      rw [cntBelow_of_le _ le_rfl, hcc, min_self]
    | cast j =>
      rw [coneSimplex_castSucc, biMap_app_snd, stdSimplex_map_app_apply, δ_last_toOrderHom_apply]
      apply Fin.ext
      show min (cntBelow Tᶜ j) (q + 1) = min (cntBelow Sᶜ j) q
      rw [cntBelow_succ, restr_compl, hT, ite_eq_right_iff.2 (fun h => absurd h.2 (by omega)),
        add_zero]
      have := cntBelow_le_card Sᶜ j
      have : Sᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin]; omega
      omega

end ShuffleSimplex

section ShuffleClosedForm

variable (R : Type u) [CommRing R]

/-- The signed shuffle sum `Σ_{#S = p} (-1)^{shufInv S} (s_ν ι_p, s_μ ι_q)` in degree `n`. -/
noncomputable def shufSumGen (n p q : ℕ) : (MC R p q).X n :=
  ∑ S : Finset (Fin n) with S.card = p, ((-1 : R) ^ shufInv S) • uchain R (shufSimplex.{u} p q S)

/-- **The Eilenberg–Zilber shuffle** `∇(ι_p ⊗ ι_q) = Σ_{(μ,ν)} sign(μ,ν) (s_ν ι_p, s_μ ι_q)`
in `C_{p+q}(Δ[p] × Δ[q]; R)`. -/
noncomputable abbrev shufSum (p q : ℕ) : (MC R p q).X (p + q) := shufSumGen R (p + q) p q

theorem shufSumGen_succ (n p q : ℕ) :
    shufSumGen R (n + 1) p q =
      (∑ S : Finset (Fin n), if S.card = p then ((-1 : R) ^ shufInv S) •
          uchain R (shufSimplex.{u} p q (S.map Fin.castSuccEmb)) else 0) +
        ∑ S : Finset (Fin n), if S.card + 1 = p then ((-1 : R) ^ shufInv
          (insert (Fin.last n) (S.map Fin.castSuccEmb))) •
            uchain R (shufSimplex.{u} p q (insert (Fin.last n) (S.map Fin.castSuccEmb))) else 0 := by
  rw [shufSumGen, Finset.sum_filter, sum_finset_fin_succ]
  simp only [Finset.card_map, card_insert_last_map, shufInv_map]

theorem shufSumGen_half_left (n p q : ℕ) (h : p + q = n) :
    (∑ S : Finset (Fin n), if S.card + 1 = p + 1 then ((-1 : R) ^ shufInv
          (insert (Fin.last n) (S.map Fin.castSuccEmb))) •
            uchain R (shufSimplex.{u} (p + 1) q (insert (Fin.last n) (S.map Fin.castSuccEmb)))
          else 0) =
      ((-1 : R) ^ q) • coneC R (p + 1) q n (mL R p q n (Fin.last (p + 1)) (shufSumGen R n p q)) := by
  rw [shufSumGen, map_sum, map_sum, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.card = p
  · rw [ite_eq_left (by omega), ite_eq_left hS, map_smul, map_smul, mL_uchain, coneC_uchain,
      ← shufSimplex_insert_last S hS h, shufInv_insert_last_map, smul_smul, pow_add,
      Finset.card_compl, Fintype.card_fin, mul_comm]
    congr 3
    omega
  · rw [ite_eq_right (by omega), ite_eq_right hS]

theorem shufSumGen_half_right (n p q : ℕ) (h : p + q = n) :
    (∑ S : Finset (Fin n), if S.card = p then ((-1 : R) ^ shufInv S) •
          uchain R (shufSimplex.{u} p (q + 1) (S.map Fin.castSuccEmb)) else 0) =
      coneC R p (q + 1) n (mR R p q n (Fin.last (q + 1)) (shufSumGen R n p q)) := by
  rw [shufSumGen, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.card = p
  · rw [ite_eq_left hS, ite_eq_left hS, map_smul, map_smul, mR_uchain, coneC_uchain,
      ← shufSimplex_map S hS h]
  · rw [ite_eq_right hS, ite_eq_right hS]

/-- **The cone-recursive shuffle chain is the standard signed shuffle sum**, in every degree:
`θ_{p,q} = Σ_{#S = p} (-1)^{shufInv S} (s_ν ι_p, s_μ ι_q)`. -/
theorem shufGen_eq_shufSumGen : ∀ (n p q : ℕ) (h : p + q = n),
    shufGen R n p q h = shufSumGen R n p q
  | 0, p, q, h => by
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [shufSumGen, Finset.sum_filter,
      Fintype.sum_eq_single ∅ (fun S hS => absurd (Finset.eq_empty_of_isEmpty S) hS)]
    simp only [Finset.card_empty, ite_true]
    rw [show shufInv (∅ : Finset (Fin 0)) = 0 by simp [shufInv], pow_zero, one_smul]
    change uchain R (originD 0 0) = _
    refine congrArg _ (Dpq_ext ?_ ?_) <;> (ext j : 1; exact Fin.ext (by omega))
  | n + 1, 0, 0, h => by omega
  | n + 1, p + 1, 0, h => by
    rw [shufGen_succ_succ_zero, shufGen_eq_shufSumGen n p 0 (by omega), shufSumGen_succ,
      shufSumGen_half_left R n p 0 (by omega), pow_zero, one_smul]
    have : (∑ S : Finset (Fin n), if S.card = p + 1 then ((-1 : R) ^ shufInv S) •
        uchain R (shufSimplex.{u} (p + 1) 0 (S.map Fin.castSuccEmb)) else 0) = 0 :=
      Finset.sum_eq_zero fun S _ => ite_eq_right (by
        have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n); omega)
    rw [this, zero_add]
  | n + 1, 0, q + 1, h => by
    rw [shufGen_succ_zero_succ, shufGen_eq_shufSumGen n 0 q (by omega), shufSumGen_succ,
      shufSumGen_half_right R n 0 q (by omega)]
    have : (∑ S : Finset (Fin n), if S.card + 1 = 0 then ((-1 : R) ^ shufInv
          (insert (Fin.last n) (S.map Fin.castSuccEmb))) •
            uchain R (shufSimplex.{u} 0 (q + 1) (insert (Fin.last n) (S.map Fin.castSuccEmb)))
          else 0) = 0 :=
      Finset.sum_eq_zero fun S _ => ite_eq_right (by omega)
    rw [this, add_zero]
  | n + 1, p + 1, q + 1, h => by
    rw [shufGen_succ_succ_succ, shufGen_eq_shufSumGen n p (q + 1) (by omega),
      shufGen_eq_shufSumGen n (p + 1) q (by omega), shufSumGen_succ,
      shufSumGen_half_left R n p (q + 1) (by omega), shufSumGen_half_right R n (p + 1) q (by omega)]
    exact add_comm _ _

/-- **The shuffle chain in closed form**: `θ_{p,q} = ∇(ι_p ⊗ ι_q)`, the standard Eilenberg–Zilber
shuffle sum (no extra global sign). -/
theorem shufGen_eq_shufSum (p q : ℕ) : shufGen R (p + q) p q rfl = shufSum R p q :=
  shufGen_eq_shufSumGen R (p + q) p q rfl

end ShuffleClosedForm

section IteratedDegeneracy

/-- The top simplex `ι_p` of `Δ[p]`. -/
abbrev topι (p : ℕ) : (Δ[p] : SSet.{u}) _⦋p⦌ := stdSimplex.objEquiv.symm (𝟙 _)

end IteratedDegeneracy

section FibreTransport

variable (R : Type u) [CommRing R]

variable (a : ℕ) (F : SSet.{u})

theorem mapΔF_app_shufSimplex {k : ℕ} (s : F _⦋k⦌) (S : Finset (Fin (a + k))) :
    (mapΔF a s).app _ (shufSimplex.{u} a k S) =
      (((shufSimplex.{u} a k S).1, F.map (shufDegR k S).op s) :
        ((Δ[a] : SSet.{u}) ⊗ F) _⦋a + k⦌) := rfl

/-- **The Δ-first shuffle in closed form**: for a `k`-simplex `s` of `F`,
`ι_a × s = ∇(ι_a ⊗ s) = Σ_{#S = a} (-1)^{shufInv S} (s_ν ι_a, s_μ s)`, where
`s_ν ι_a = (shufSimplex a k S).1` and `s_μ s = F.map (shufDegR k S).op s`. -/
theorem shufΔ_uchain_eq_sum (k : ℕ) (s : F _⦋k⦌) :
    shufΔ R a F k (uchain R s) = ∑ S : Finset (Fin (a + k)) with S.card = a,
      ((-1 : R) ^ shufInv S) • uchain R (Z := (Δ[a] : SSet.{u}) ⊗ F)
        ((shufSimplex.{u} a k S).1, F.map (shufDegR k S).op s) := by
  rw [shufΔ_uchain, shufGen_eq_shufSum, shufSum, shufSumGen, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, uchain_map]
  rfl

end FibreTransport

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration
