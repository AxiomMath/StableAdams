module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.HomologyZero
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.EigenvalueTwoRank
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.SecondPage
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.NormalizedHomology
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The axes of the second page

For a degreewise surjection `φ : A ⟶ B` of simplicial modules over a field of characteristic zero
with connected kernel `K`:

* `e2Equiv`: `E²_{a,a+b} ≃ H_a(N(U B)) ⊗ H_b(U K)`, carrying `ψ` to `ψ_B ⊗ ψ_K` (`e2Equiv_psi`);
* **bottom row** (`rank_eig2_bottom`): the rank of the eigenvalue-`2` subspace of `ψ` on
  `E²_{k,k}` is that of `ψ²` on `H_k(U B)`;
* **left column** (`rank_eig2_left`, connected `B`): on `E²_{0,b}` it is that of `ψ²` on
  `H_b(U K)`, and for `b ≥ 1` the page is annihilated by `(X - 2) S` with `S(2) ≠ 0`
  (`aeval_left_eq_zero`).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite Finset TensorProduct Polynomial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.ProjectiveTensor StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Weight decompositions and the simple root `2` -/

section Simple

variable {R : Type u} [Field R] [CharZero R] {V : Type u} [AddCommGroup V] [Module R V]

/-- The factor `Π_{w ≥ 2} (X - 2^w)`. -/
def sFac (n : ℕ) : R[X] :=
  ∏ w ∈ (range n).filter (fun w => w ≠ 0 ∧ w ≠ 1), (X - C ((2 : R) ^ w))

lemma sFac_eval_two (n : ℕ) : (sFac (R := R) n).eval 2 ≠ 0 := by
  rw [sFac, eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Finset.mem_filter, mem_range] at hw
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  intro h2
  have h2' : ((2 ^ w : ℕ) : R) = ((2 : ℕ) : R) := by push_cast; exact h2.symm
  have := Nat.cast_injective h2'
  have h4 : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

omit [CharZero R] in
/-- **A positive-weight decomposition has `2` as at most a simple root.** -/
theorem WeightDecomp.aeval_simple {T : Module.End R V} (D : WeightDecomp T) :
    aeval T ((X - C 2) * sFac (R := R) D.n) = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  have hx1 : x = ∑ w ∈ range D.n, D.E w x := by
    have := LinearMap.congr_fun D.sum_eq x
    rw [LinearMap.sum_apply] at this
    rw [this, Module.End.one_apply]
  rw [hx1, map_sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [mem_range] at hw
  have heig : T (D.E w x) = ((2 : R) ^ w) • D.E w x := by
    rw [← Module.End.mul_apply, D.T_E w hw, LinearMap.smul_apply]
  rw [aeval_apply_of_eq_smul heig]
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · rw [D.zero_eq, LinearMap.zero_apply, smul_zero]
  rcases eq_or_ne w 1 with rfl | hw1
  · rw [eval_mul, eval_sub, eval_X, eval_C, pow_one, sub_self, zero_mul, zero_smul]
  · have hmem : w ∈ (range D.n).filter (fun w => w ≠ 0 ∧ w ≠ 1) := by
      simp only [Finset.mem_filter, mem_range]
      omega
    rw [eval_mul, sFac, eval_prod, Finset.prod_eq_zero hmem (by rw [eval_sub, eval_X, eval_C,
      sub_self]), mul_zero, zero_smul]

end Simple

/-! ### The second-page equivalence -/

section E2

variable {R : Type u} [Field R] [CharZero R] {A B : SimplicialObject (ModuleCat.{u} R)}
  (φ : A ⟶ B) [Fibration (Umap φ)] (hφ : ∀ n, Function.Surjective (φ.app n).hom)
  (hK : Subsingleton ((moore (kerObj φ)).homology 0))

omit [CharZero R] in
include hφ hK in
lemma edgeCompat_θD (b : ℕ) : EdgeCompat R b (Umap φ) (NH R b (UM (kerObj φ))) (θD φ hφ b) :=
  edgeCompat_of_faceCoef R b (Umap φ) _ _ (faceCoef_comp_θ (R := R) φ hφ hK b)

omit [CharZero R] in
lemma projective_NR (n : ℕ) : Module.Projective R ((NR R (UM B)).X n) := inferInstance

omit [CharZero R] in
lemma projective_H (n : ℕ) : Module.Projective R (H (NR R (UM B)) n) := inferInstance

/-- **The second page** `E²_{a,a+b} ≃ H_a(N(U B)) ⊗ H_b(U K)`. -/
def e2Equiv (a b : ℕ) : E (baseFiltration (Umap φ) R) 1 (a : ℤ) (a + b) ≃ₗ[R]
    Hc (NR R (UM B)) a ⊗[R] NH R b (UM (kerObj φ)) :=
  ((secondPageEquiv R (Umap φ) a b).trans
    (hcIso (untwistIso R b (Umap φ) _ (θD φ hφ b) (edgeCompat_θD φ hφ hK b)) a)).trans
    ((hcIso (tensorIso (UM B) (NH R b (UM (kerObj φ)))).symm a).trans
      (comparisonEquiv (NH R b (UM (kerObj φ))) projective_NR projective_H a).symm)

omit [CharZero R] in
include hφ hK in
lemma untwist_conj (b : ℕ) :
    (untwistIso R b (Umap φ) _ (θD φ hφ b) (edgeCompat_θD φ hφ hK b)).hom ≫ NBc φ b =
      tCM φ b ≫ (untwistIso R b (Umap φ) _ (θD φ hφ b) (edgeCompat_θD φ hφ hK b)).hom := by
  ext a' : 1
  ext1
  refine LinearMap.ext fun c => ?_
  exact (untwistX_naturality φ φ (mulS A 2) (mulS B 2) (sq_two φ) hφ hφ hK b a' c).symm

omit [CharZero R] in
/-- **`e2Equiv` carries `ψ` to `ψ_B ⊗ ψ_K`.** -/
theorem e2Equiv_psi (a b : ℕ) (x : E (baseFiltration (Umap φ) R) 1 (a : ℤ) (a + b)) :
    e2Equiv φ hφ hK a b ((psiF φ).Emap 1 a (a + b) x) =
      TensorProduct.map (TB2 (B := B) a) (hK2 φ b).hom (e2Equiv φ hφ hK a b x) := by
  simp only [e2Equiv, LinearEquiv.trans_apply]
  rw [secondPageEquiv_naturality, ← hcMap_conj _ _ _ (untwist_conj φ hφ hK b),
    ← hcMap_conj _ _ _ (tensor_conj φ b)]
  generalize hcIso (tensorIso (UM B) (NH R b (UM (kerObj φ)))).symm a _ = z
  obtain ⟨y, rfl⟩ := (comparisonEquiv (NH R b (UM (kerObj φ))) projective_NR projective_H a).surjective z
  rw [LinearEquiv.symm_apply_apply]
  apply (comparisonEquiv (NH R b (UM (kerObj φ))) projective_NR projective_H a).injective
  rw [LinearEquiv.apply_symm_apply, comparisonEquiv_apply, comparisonEquiv_apply, comparison_TBc]

/-- `H_k(U B) ≃ Hc(N(U B))_k`, intertwining `ψ²`. -/
def normHc (G : SimplicialObject (ModuleCat.{u} R)) (m : ℕ) :
    ((UM G).chainComplex (ModuleCat.of R R)).homology m ≃ₗ[R] Hc (NR R (UM G)) m :=
  (normEquiv G m).trans (hcEquivHomology _ m).symm

omit [CharZero R] in
lemma normHc_psi (G : SimplicialObject (ModuleCat.{u} R)) (m : ℕ)
    (y : ((UM G).chainComplex (ModuleCat.of R R)).homology m) :
    normHc G m (psiEnd G m 2 y) =
      hcMap (normalizedChainComplexMap (psi G 2) (ModuleCat.of R R)) m (normHc G m y) := by
  apply (hcEquivHomology _ m).injective
  simp only [normHc, LinearEquiv.trans_apply]
  rw [hcEquivHomology_naturality, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (normEquiv_naturality G m (psi G 2) y).symm

/-- `Hc ⊗ H_0(U K) ≃ Hc` through the augmentation. -/
def bottomEquiv (V : Type u) [AddCommGroup V] [Module R V] :
    V ⊗[R] NH R 0 (UM (kerObj φ)) ≃ₗ[R] V :=
  letI := (nH_vanish_of_moore R 0 (kerObj φ) (fun _ h => absurd h (Nat.not_lt_zero _)) hK).1
  (LinearEquiv.lTensor V (asIso (εN R (UM (kerObj φ)))).toLinearEquiv).trans (TensorProduct.rid R V)

omit [CharZero R] [Fibration (Umap φ)] in
lemma bottomEquiv_tmul (V : Type u) [AddCommGroup V] [Module R V] (z : V)
    (m : NH R 0 (UM (kerObj φ))) :
    bottomEquiv φ hK V (z ⊗ₜ m) = (εN R (UM (kerObj φ))).hom m • z := rfl

omit [CharZero R] [Fibration (Umap φ)] in
lemma bottomEquiv_intertwine (V : Type u) [AddCommGroup V] [Module R V] (T : Module.End R V)
    (y : V ⊗[R] NH R 0 (UM (kerObj φ))) :
    bottomEquiv φ hK V (TensorProduct.map T (hK2 φ 0).hom y) = T (bottomEquiv φ hK V y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
  | tmul z m =>
    rw [TensorProduct.map_tmul, bottomEquiv_tmul, bottomEquiv_tmul, map_smul]
    congr 1
    exact congrArg (fun f => f.hom m)
      (nH_εN R (Umap (kerMap φ φ (mulS A 2) (mulS B 2) (sq_two φ))))

omit [CharZero R] in
include hφ hK in
/-- **The bottom row**: `rank eig₂(ψ, E²_{k,k}) = rank eig₂(ψ², H_k(U B))`. -/
theorem rank_eig2_bottom (k : ℕ) :
    Module.rank R (eig2 (psiEnd B k 2)) =
      Module.rank R (eig2 ((psiF φ).Emap 1 k (k + 0))) := by
  rw [rank_eig2_eq_of_equiv (normHc B k) (normHc_psi B k),
    ← rank_eig2_eq_of_equiv (bottomEquiv φ hK _) (bottomEquiv_intertwine φ hK _ _),
    ← rank_eig2_eq_of_equiv (e2Equiv φ hφ hK k 0) (e2Equiv_psi φ hφ hK k 0)]

/-- `H_0(N(U B)) ⊗ M ≃ M` through the augmentation. -/
def leftEquiv (hB : Subsingleton ((moore B).homology 0)) (M : Type u) [AddCommGroup M]
    [Module R M] : Hc (NR R (UM B)) 0 ⊗[R] M ≃ₗ[R] M :=
  letI := (nH_vanish_of_moore R 0 B (fun _ h => absurd h (Nat.not_lt_zero _)) hB).1
  (LinearEquiv.rTensor M ((hcEquivHomology _ 0).trans (asIso (εN R (UM B))).toLinearEquiv)).trans
    (TensorProduct.lid R M)

omit [CharZero R] in
lemma leftEquiv_tmul (hB : Subsingleton ((moore B).homology 0)) (M : Type u) [AddCommGroup M]
    [Module R M] (z : Hc (NR R (UM B)) 0) (m : M) :
    leftEquiv hB M (z ⊗ₜ m) = (εN R (UM B)).hom (hcEquivHomology _ 0 z) • m := rfl

omit [CharZero R] in
lemma leftEquiv_intertwine (hB : Subsingleton ((moore B).homology 0)) (M : Type u) [AddCommGroup M]
    [Module R M] (h : Module.End R M) (y : Hc (NR R (UM B)) 0 ⊗[R] M) :
    leftEquiv hB M (TensorProduct.map (TB2 (B := B) 0) h y) = h (leftEquiv hB M y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul z m =>
    rw [TensorProduct.map_tmul, leftEquiv_tmul, leftEquiv_tmul, map_smul]
    congr 1
    rw [TB2, hcEquivHomology_naturality]
    exact congrArg (fun f => f.hom (hcEquivHomology _ 0 z)) (nH_εN R (Umap (mulS B 2)))

omit [CharZero R] [Fibration (Umap φ)] in
lemma hK2_psi (b : ℕ) (y : ((UM (kerObj φ)).chainComplex (ModuleCat.of R R)).homology b) :
    normEquiv (kerObj φ) b (psiEnd (kerObj φ) b 2 y) =
      (hK2 φ b).hom (normEquiv (kerObj φ) b y) := by
  have hKt : Umap (kerMap φ φ (mulS A 2) (mulS B 2) (sq_two φ)) = psi (kerObj φ) 2 := by
    rw [kerMap_two]
  simp only [hK2, hKt]
  exact (normEquiv_naturality (kerObj φ) b (psi (kerObj φ) 2) y).symm

omit [CharZero R] in
include hφ hK in
/-- **The left column**: `rank eig₂(ψ, E²_{0,b}) = rank eig₂(ψ², H_b(U K))`. -/
theorem rank_eig2_left (hB : Subsingleton ((moore B).homology 0)) (b : ℕ) :
    Module.rank R (eig2 ((psiF φ).Emap 1 ((0 : ℕ) : ℤ) (0 + b))) =
      Module.rank R (eig2 (psiEnd (kerObj φ) b 2)) := by
  rw [rank_eig2_eq_of_equiv (normEquiv (kerObj φ) b) (hK2_psi φ b),
    rank_eig2_eq_of_equiv (e2Equiv φ hφ hK 0 b) (e2Equiv_psi φ hφ hK 0 b)]
  exact rank_eig2_eq_of_equiv (leftEquiv hB _) (leftEquiv_intertwine hB _ (hK2 φ b).hom)

include hφ hK in
/-- **The left column has `2` as at most a simple root** (`b ≥ 1`). -/
theorem aeval_left_eq_zero (hB : Subsingleton ((moore B).homology 0)) (b : ℕ) (hb : 0 < b) :
    ∃ S : R[X], S.eval 2 ≠ 0 ∧ aeval ((psiF φ).Emap 1 ((0 : ℕ) : ℤ) (0 + b)) ((X - C 2) * S) = 0 := by
  have hKt : Umap (kerMap φ φ (mulS A 2) (mulS B 2) (sq_two φ)) = psi (kerObj φ) 2 := by
    rw [kerMap_two]
  have D' : WeightDecomp (R := R) (hK2 φ b).hom := by
    rw [hK2, hKt]
    exact nHDecomp (kerObj φ) hK b hb
  refine ⟨sFac D'.n, sFac_eval_two _, LinearMap.ext fun x => ?_⟩
  let e := (e2Equiv φ hφ hK 0 b).trans (leftEquiv hB (NH R b (UM (kerObj φ))))
  have he : ∀ y, e ((psiF φ).Emap 1 ((0 : ℕ) : ℤ) (0 + b) y) = (hK2 φ b).hom (e y) := by
    intro y
    simp only [e, LinearEquiv.trans_apply]
    rw [e2Equiv_psi, leftEquiv_intertwine hB _ (hK2 φ b).hom]
  apply e.injective
  rw [LinearMap.zero_apply, map_zero]
  have := aeval_intertwine e.toLinearMap he ((X - C 2) * sFac (R := R) D'.n) x
  simp only [LinearEquiv.coe_coe] at this
  rw [this, D'.aeval_simple, LinearMap.zero_apply]

end E2

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
