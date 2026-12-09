module

public import StableAdams.Algebra.Homology.EilenbergZilber.Cochains
public import StableAdams.Algebra.Homology.EilenbergZilber.AcyclicModelsHomotopy
public import StableAdams.Algebra.Homology.TotalComplex.Staircase
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The Eilenberg–Zilber retract on cochains

Pairing cochains with the free chains turns the natural chain maps `∇`, `AW` and the homotopy `η`
into natural cochain maps between the diagonal cochains `D^n(S) = (S.cell n n → k)` and the total
cochains `T^n(S) = Staircase.Tot` of the cochain double complex.

* `nablaS : D^n ⟶ T^n`, `awS : T^n ⟶ D^n`, `etaS : D^{n+1} ⟶ D^n`;
* **`nablaS_δD`**, **`awS_δTC`**: they are cochain maps;
* **`awS_nablaS_zero`**, **`awS_nablaS_succ`**: `AW^* ∇^* = id - η^* δ - δ η^*`;
* naturality of `awS` and `nablaS` in the bisimplicial set (`preC_awS`, `resTC_nablaS`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

variable {k : Type*} [AddCommGroup k] {S S' : Bis}

/-- The cochain system of bisimplicial sets: `X S p q = (S.cell p q → k)`. -/
abbrev CX (k : Type*) (S : Bis) (p q : ℕ) : Type _ := cell S p q → k

/-- Total cochains. -/
abbrev TCo (k : Type*) [AddCommGroup k] (S : Bis) (n : ℕ) : Type _ :=
  Staircase.Tot (fun (S : Bis) p q => CX k S p q) S n

/-- The total coboundary of cochains. -/
abbrev δTC (k : Type*) [AddCommGroup k] (S : Bis) (n : ℕ) : TCo k S n →+ TCo k S (n + 1) :=
  Staircase.δT (X := fun (S : Bis) p q => CX k S p q) (fun S p q => dhC k S p q)
    (fun S p q => dvC k S p q) S n

/-- Pullback of total cochains. -/
abbrev resTC (k : Type*) [AddCommGroup k] {S S' : Bis} (F : S ⟶ S') (n : ℕ) :
    TCo k S' n →+ TCo k S n :=
  Staircase.resT (X := fun (S : Bis) p q => CX k S p q) (fun {_ _} F p q => preC k F p q) F n

/-! ### Pairings -/

/-- Pairing of diagonal cochains with diagonal chains. -/
def pairD {n : ℕ} (φ : cell S n n → k) : CD S n →+ k :=
  Finsupp.liftAddHom fun s => zmultiplesHom k (φ s)

lemma pairD_single {n : ℕ} (φ : cell S n n → k) (s : cell S n n) (z : ℤ) :
    pairD φ (single s z) = z • φ s := by
  simp [pairD]

lemma pairD_add {n : ℕ} (φ ψ : cell S n n → k) (c : CD S n) :
    pairD (φ + ψ) c = pairD φ c + pairD ψ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']; abel
  | single s z => simp [pairD_single, smul_add]

lemma pairD_neg {n : ℕ} (φ : cell S n n → k) (c : CD S n) : pairD (-φ) c = -pairD φ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', neg_add]
  | single s z => simp [pairD_single]

lemma pairD_sub {n : ℕ} (φ ψ : cell S n n → k) (c : CD S n) :
    pairD (φ - ψ) c = pairD φ c - pairD ψ c := by
  rw [sub_eq_add_neg, pairD_add, pairD_neg, sub_eq_add_neg]

lemma cochain_ext {n : ℕ} {φ ψ : cell S n n → k}
    (h : ∀ s, pairD φ (single s 1) = pairD ψ (single s 1)) : φ = ψ := by
  funext s
  simpa [pairD_single] using h s

lemma pairD_δD {n : ℕ} (φ : cell S n n → k) (c : CD S (n + 1)) :
    pairD (δD k S n φ) c = pairD φ (dD S n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single s z =>
    rw [pairD_single, dD_single, map_sum, δD_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, pairD_single, smul_comm]

lemma pairD_preC (F : S ⟶ S') {n : ℕ} (φ : cell S' n n → k) (c : CD S n) :
    pairD (preC k F n n φ) c = pairD φ (CDmap F n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single s z =>
    rw [pairD_single, show CDmap F n (single s z) = single ((F.app _).app _ s) z by
      simp [CDmap, mapDomain_single], pairD_single]
    rfl

/-- Pairing of total cochains with total chains. -/
def pairT {n : ℕ} (ψ : TCo k S n) : CT S n →+ k :=
  Finsupp.liftAddHom fun g => zmultiplesHom k (ψ g.1 g.2)

lemma pairT_mkT {n p q : ℕ} (h : p + q = n) (ψ : TCo k S n) (s : cell S p q) (z : ℤ) :
    pairT ψ (single (mkT p q h s) z) = z • ψ ⟨(p, q), h⟩ s := by
  simp [pairT]

lemma pairT_add {n : ℕ} (ψ ψ' : TCo k S n) (c : CT S n) :
    pairT (ψ + ψ') c = pairT ψ c + pairT ψ' c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']; abel
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change pairT (ψ + ψ') (single (mkT p q h s) z) = pairT ψ (single (mkT p q h s) z) +
      pairT ψ' (single (mkT p q h s) z)
    rw [pairT_mkT, pairT_mkT, pairT_mkT, ← smul_add]
    rfl

lemma totCochain_ext {n : ℕ} {ψ ψ' : TCo k S n}
    (h : ∀ p q (hpq : p + q = n) s, pairT ψ (single (mkT p q hpq s) 1) =
      pairT ψ' (single (mkT p q hpq s) 1)) : ψ = ψ' := by
  funext ⟨⟨p, q⟩, hpq⟩ s
  simpa [pairT_mkT] using h p q hpq s

lemma pairT_hpart {n p q : ℕ} (h : p + q = n + 1) (ψ : TCo k S n) (s : cell S p q) :
    pairT ψ (hpart n p q h s) = Staircase.hc (fun S p q => dhC k S p q) ψ p q h s := by
  rcases p with _ | p
  · simp [hpart, Staircase.hc]
  · simp only [hpart, hS, map_sum, map_zsmul, pairT_mkT, one_smul]
    rfl

lemma pairT_vpart {n p q : ℕ} (h : p + q = n + 1) (ψ : TCo k S n) (s : cell S p q) :
    pairT ψ (vpart n p q h s) = Staircase.vc (fun S p q => dvC k S p q) ψ p q h s := by
  rcases q with _ | q
  · simp [vpart, Staircase.vc]
  · simp only [vpart, vS, map_sum, map_zsmul, pairT_mkT, one_smul]
    rfl

lemma pairT_δTC {n : ℕ} (ψ : TCo k S n) (c : CT S (n + 1)) :
    pairT (δTC k S n ψ) c = pairT ψ (dT S n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change pairT (δTC k S n ψ) (single (mkT p q h s) z) = pairT ψ (dT S n (single (mkT p q h s) z))
    rw [pairT_mkT, dT_mkT, map_zsmul, dTgen, map_add, map_zsmul, pairT_hpart, pairT_vpart]
    rfl

lemma pairT_resTC (F : S ⟶ S') {n : ℕ} (ψ : TCo k S' n) (c : CT S n) :
    pairT (resTC k F n ψ) c = pairT ψ (CTmap F n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change pairT (resTC k F n ψ) (single (mkT p q h s) z) = pairT ψ (CTmap F n (single (mkT p q h s) z))
    rw [pairT_mkT, CTmap_mkT, pairT_mkT]
    rfl

lemma pairD_zero {n : ℕ} (c : CD S n) : pairD (0 : cell S n n → k) c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, hc, hc', add_zero]
  | single s z => simp [pairD_single]

lemma pairT_zero {n : ℕ} (c : CT S n) : pairT (0 : TCo k S n) c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, hc, hc', add_zero]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change pairT (0 : TCo k S n) (single (mkT p q h s) z) = 0
    rw [pairT_mkT]
    exact smul_zero z

/-! ### The dual maps -/

variable (k S) in
/-- **`∇^*`**: diagonal cochains to total cochains. -/
def nablaS (n : ℕ) : (cell S n n → k) →+ TCo k S n where
  toFun φ pq s := pairD φ (nabla (zz n) S (single (mkT pq.1.1 pq.1.2 pq.2 s) 1))
  map_zero' := by funext pq s; exact pairD_zero _
  map_add' φ ψ := by funext pq s; exact pairD_add _ _ _

variable (k S) in
/-- **`AW^*`**: total cochains to diagonal cochains. -/
def awS (n : ℕ) : TCo k S n →+ (cell S n n → k) where
  toFun ψ s := pairT ψ (aw (ww n) S (single s 1))
  map_zero' := by funext s; exact pairT_zero _
  map_add' ψ ψ' := by funext s; exact pairT_add _ _ _

variable (k S) in
/-- **`η^*`**: the dual homotopy. -/
def etaS (n : ℕ) : (cell S (n + 1) (n + 1) → k) →+ (cell S n n → k) where
  toFun φ s := pairD φ (etaOp (eta n) S (single s 1))
  map_zero' := by funext s; exact pairD_zero _
  map_add' φ ψ := by funext s; exact pairD_add _ _ _

lemma pairT_nablaS {n : ℕ} (φ : cell S n n → k) (c : CT S n) :
    pairT (nablaS k S n φ) c = pairD φ (nabla (zz n) S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change pairT (nablaS k S n φ) (single (mkT p q h s) z) = pairD φ (nabla (zz n) S (single (mkT p q h s) z))
    rw [pairT_mkT, show single (mkT p q h s) z = z • single (mkT p q h s) 1 from
      (smul_single_one _ _).symm, map_zsmul, map_zsmul]
    rfl

lemma pairD_awS {n : ℕ} (ψ : TCo k S n) (c : CD S n) :
    pairD (awS k S n ψ) c = pairT ψ (aw (ww n) S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single s z =>
    rw [pairD_single, show single s z = z • single s 1 from (smul_single_one _ _).symm, map_zsmul,
      map_zsmul]
    rfl

lemma pairD_etaS {n : ℕ} (φ : cell S (n + 1) (n + 1) → k) (c : CD S n) :
    pairD (etaS k S n φ) c = pairD φ (etaOp (eta n) S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single s z =>
    rw [pairD_single, show single s z = z • single s 1 from (smul_single_one _ _).symm, map_zsmul,
      map_zsmul]
    rfl

/-- **`∇^*` is a cochain map.** -/
theorem nablaS_δD {n : ℕ} (φ : cell S n n → k) :
    δTC k S n (nablaS k S n φ) = nablaS k S (n + 1) (δD k S n φ) := by
  refine totCochain_ext fun p q h s => ?_
  rw [pairT_δTC, pairT_nablaS, ← nabla_chain, ← pairD_δD, ← pairT_nablaS]

/-- **`AW^*` is a cochain map.** -/
theorem awS_δTC {n : ℕ} (ψ : TCo k S n) :
    δD k S n (awS k S n ψ) = awS k S (n + 1) (δTC k S n ψ) := by
  refine cochain_ext fun s => ?_
  rw [pairD_δD, pairD_awS, ← aw_chain, ← pairT_δTC, ← pairD_awS]

/-- **The dual homotopy in degree `0`**: `AW^* ∇^* φ = φ - η^* δ φ`. -/
theorem awS_nablaS_zero (φ : cell S 0 0 → k) :
    awS k S 0 (nablaS k S 0 φ) = φ - etaS k S 0 (δD k S 0 φ) := by
  refine cochain_ext fun s => ?_
  have hz := homotopy_zero (S := S) (single s 1)
  have e : nabla (zz 0) S (aw (ww 0) S (single s 1)) =
      single s 1 - dD S 0 (etaOp (eta 0) S (single s 1)) := by rw [hz]; abel
  rw [pairD_awS, pairT_nablaS, e, map_sub, sub_eq_add_neg φ, pairD_add, pairD_neg, pairD_etaS,
    pairD_δD, sub_eq_add_neg]

/-- **The dual homotopy in positive degree**: `AW^* ∇^* φ = φ - η^* δ φ - δ η^* φ`. -/
theorem awS_nablaS_succ (n : ℕ) (φ : cell S (n + 1) (n + 1) → k) :
    awS k S (n + 1) (nablaS k S (n + 1) φ) =
      φ - etaS k S (n + 1) (δD k S (n + 1) φ) - δD k S n (etaS k S n φ) := by
  refine cochain_ext fun s => ?_
  have hz := homotopy_succ n (S := S) (single s 1)
  have e : nabla (zz (n + 1)) S (aw (ww (n + 1)) S (single s 1)) =
      single s 1 - dD S (n + 1) (etaOp (eta (n + 1)) S (single s 1)) -
        etaOp (eta n) S (dD S n (single s 1)) := by rw [sub_sub, hz, sub_sub_cancel]
  rw [pairD_awS, pairT_nablaS, e, map_sub, map_sub, pairD_sub, pairD_sub]
  simp only [pairD_etaS, pairD_δD]

/-! ### Naturality -/

variable (F : S ⟶ S')

lemma preC_awS {n : ℕ} (ψ : TCo k S' n) :
    preC k F n n (awS k S' n ψ) = awS k S n (resTC k F n ψ) := by
  refine cochain_ext fun s => ?_
  rw [pairD_preC, pairD_awS, aw_natural, ← pairT_resTC, ← pairD_awS]

lemma resTC_nablaS {n : ℕ} (φ : cell S' n n → k) :
    resTC k F n (nablaS k S' n φ) = nablaS k S n (preC k F n n φ) := by
  refine totCochain_ext fun p q h s => ?_
  rw [pairT_resTC, pairT_nablaS, nabla_natural, ← pairD_preC, ← pairT_nablaS]

end Diag

end StableAdams.EtaleHomotopyType
