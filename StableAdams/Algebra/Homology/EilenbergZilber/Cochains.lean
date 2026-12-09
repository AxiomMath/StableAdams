module

public import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalChains
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Algebra.Homology.EilenbergZilber.AlternatingDoubleSum

@[expose] public section

/-!
# Cochains on bisimplicial sets

For a bisimplicial set `S` and an abelian group `k`:

* `dhC`, `dvC`: the horizontal and vertical coboundaries on `(p, q)`-cochains `S.cell p q → k`;
  `δD`: the coboundary on diagonal cochains; `preC F`: pullback along a map `F` of bisimplicial sets;
* **`dhC_dhC`**, **`dvC_dvC`**, **`dhC_dvC`**, `preC_dhC`, `preC_dvC`, `preC_δD`, `δD_δD`: the laws of
  a double complex, natural in `S`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

variable (k : Type*) [AddCommGroup k] (S : Bis)

/-- **The horizontal coboundary.** -/
def dhC (p q : ℕ) : (cell S p q → k) →+ (cell S (p + 1) q → k) where
  toFun φ s := ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • φ (act (δ i) (𝟙 _) s)
  map_zero' := by funext s; simp
  map_add' φ ψ := by funext s; simp [Finset.sum_add_distrib, smul_add]

/-- **The vertical coboundary.** -/
def dvC (p q : ℕ) : (cell S p q → k) →+ (cell S p (q + 1) → k) where
  toFun φ s := ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (act (𝟙 _) (δ j) s)
  map_zero' := by funext s; simp
  map_add' φ ψ := by funext s; simp [Finset.sum_add_distrib, smul_add]

/-- **The diagonal coboundary.** -/
def δD (n : ℕ) : (cell S n n → k) →+ (cell S (n + 1) (n + 1) → k) where
  toFun φ s := ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • φ (dface i s)
  map_zero' := by funext s; simp
  map_add' φ ψ := by funext s; simp [Finset.sum_add_distrib, smul_add]

variable {S}

/-- Pullback of cochains along a map of bisimplicial sets. -/
def preC {S' : Bis} (F : S ⟶ S') (p q : ℕ) : (cell S' p q → k) →+ (cell S p q → k) where
  toFun φ s := φ ((F.app _).app _ s)
  map_zero' := rfl
  map_add' _ _ := rfl

variable {k}

lemma dhC_apply {p q : ℕ} (φ : cell S p q → k) (s : cell S (p + 1) q) :
    dhC k S p q φ s = ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • φ (act (δ i) (𝟙 _) s) := rfl

lemma dvC_apply {p q : ℕ} (φ : cell S p q → k) (s : cell S p (q + 1)) :
    dvC k S p q φ s = ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (act (𝟙 _) (δ j) s) := rfl

lemma δD_apply {n : ℕ} (φ : cell S n n → k) (s : cell S (n + 1) (n + 1)) :
    δD k S n φ s = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • φ (dface i s) := rfl

/-- **Horizontal coboundaries square to zero.** -/
theorem dhC_dhC (p q : ℕ) (φ : cell S p q → k) : dhC k S (p + 1) q (dhC k S p q φ) = 0 := by
  funext s
  simp only [dhC_apply, Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [Finset.sum_comm]
  have := alt_double_sum p (fun i j => φ (act (δ i ≫ δ j) (𝟙 _) s)) (fun i j hij => by
    have H : j ≤ Fin.castSucc i := by simpa [Fin.le_def] using hij
    rw [← δ_comp_δ'' H])
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add, add_comm, ← act_comp, Category.id_comp]

/-- **Vertical coboundaries square to zero.** -/
theorem dvC_dvC (p q : ℕ) (φ : cell S p q → k) : dvC k S p (q + 1) (dvC k S p q φ) = 0 := by
  funext s
  simp only [dvC_apply, Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [Finset.sum_comm]
  have := alt_double_sum q (fun i j => φ (act (𝟙 _) (δ i ≫ δ j) s)) (fun i j hij => by
    have H : j ≤ Fin.castSucc i := by simpa [Fin.le_def] using hij
    rw [← δ_comp_δ'' H])
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add, add_comm, ← act_comp, Category.id_comp]

/-- **The two coboundaries commute.** -/
theorem dhC_dvC (p q : ℕ) (φ : cell S p q → k) :
    dhC k S p (q + 1) (dvC k S p q φ) = dvC k S (p + 1) q (dhC k S p q φ) := by
  funext s
  simp only [dhC_apply, dvC_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← act_comp, ← act_comp, Category.id_comp, Category.comp_id, Category.id_comp,
    Category.comp_id]

variable {S' : Bis} (F : S ⟶ S')

lemma preC_dhC (p q : ℕ) (φ : cell S' p q → k) :
    preC k F (p + 1) q (dhC k S' p q φ) = dhC k S p q (preC k F p q φ) := by
  funext s
  simp only [preC, dhC_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, act_natural]

lemma preC_dvC (p q : ℕ) (φ : cell S' p q → k) :
    preC k F p (q + 1) (dvC k S' p q φ) = dvC k S p q (preC k F p q φ) := by
  funext s
  simp only [preC, dvC_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, act_natural]

lemma preC_δD (n : ℕ) (φ : cell S' n n → k) :
    preC k F (n + 1) (n + 1) (δD k S' n φ) = δD k S n (preC k F n n φ) := by
  funext s
  simp only [preC, δD_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dface, act_natural]

lemma preC_comp {S'' : Bis} (G : S' ⟶ S'') (p q : ℕ) (φ : cell S'' p q → k) :
    preC k (F ≫ G) p q φ = preC k F p q (preC k G p q φ) := rfl

end Diag

end StableAdams.EtaleHomotopyType
