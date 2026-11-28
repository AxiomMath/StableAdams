module

public import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalChains
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Algebra.Homology.EilenbergZilber.AlternatingDoubleSum

@[expose] public section

/-!
# The total complex of a bisimplicial set

`CT S n` is the free abelian group on the cells `s ∈ S.cell p q` with `p + q = n`. The differential
`dT` is the horizontal alternating face sum plus `(-1)^p` times the vertical one.

* `hS`, `vS`: horizontal and vertical faces; `hpart`, `vpart`, `dTgen`, `dT`;
* **`dT_dT`**: `dT ∘ dT = 0`;
* `CTmap`, `CTmap_dT`: naturality in the bisimplicial set.
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

/-- Pairs of total degree `n`. -/
abbrev AD (n : ℕ) : Type := {pq : ℕ × ℕ // pq.1 + pq.2 = n}

variable (S : Bis)

/-- Generators of total degree `n`. -/
abbrev TG (n : ℕ) : Type := Σ pq : AD n, cell S pq.1.1 pq.1.2

/-- **Total `n`-chains.** -/
abbrev CT (n : ℕ) : Type := TG S n →₀ ℤ

variable {S}

/-- A generator. -/
abbrev mkT {n : ℕ} (p q : ℕ) (h : p + q = n) (s : cell S p q) : TG S n := ⟨⟨(p, q), h⟩, s⟩

/-- Horizontal faces. -/
def hS {n : ℕ} (p q : ℕ) (h : p + q = n) (s : cell S (p + 1) q) : CT S n :=
  ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • single (mkT p q h (act (δ i) (𝟙 _) s)) 1

/-- Vertical faces. -/
def vS {n : ℕ} (p q : ℕ) (h : p + q = n) (s : cell S p (q + 1)) : CT S n :=
  ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • single (mkT p q h (act (𝟙 _) (δ j) s)) 1

/-- The horizontal part of the differential of a generator. -/
def hpart (n : ℕ) : (p q : ℕ) → p + q = n + 1 → cell S p q → CT S n
  | 0, _, _, _ => 0
  | p + 1, q, h, s => hS p q (by omega) s

/-- The vertical part of the differential of a generator. -/
def vpart (n : ℕ) : (p q : ℕ) → p + q = n + 1 → cell S p q → CT S n
  | _, 0, _, _ => 0
  | p, q + 1, h, s => vS p q (by omega) s

/-- The differential of a generator. -/
def dTgen (n p q : ℕ) (h : p + q = n + 1) (s : cell S p q) : CT S n :=
  hpart n p q h s + ((-1 : ℤ) ^ p) • vpart n p q h s

variable (S) in
/-- **The total differential.** -/
def dT (n : ℕ) : CT S (n + 1) →+ CT S n :=
  Finsupp.liftAddHom fun g => zmultiplesHom _ (dTgen n g.1.1.1 g.1.1.2 g.1.2 g.2)

lemma dT_mkT (n p q : ℕ) (h : p + q = n + 1) (s : cell S p q) (z : ℤ) :
    dT S n (single (mkT p q h s) z) = z • dTgen n p q h s := by
  simp [dT]

lemma dT_sum_smul {ι : Type*} (t : Finset ι) (n : ℕ) (c : ι → ℤ) (g : ι → TG S (n + 1)) :
    dT S n (∑ i ∈ t, c i • single (g i) 1) =
      ∑ i ∈ t, c i • dTgen n (g i).1.1.1 (g i).1.1.2 (g i).1.2 (g i).2 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, show g i = mkT (g i).1.1.1 (g i).1.1.2 (g i).1.2 (g i).2 from rfl, dT_mkT, one_smul]

/-- Horizontal faces twice vanish. -/
lemma hh_zero (n p q : ℕ) (h : p + q = n + 1) (s : cell S (p + 1) q) :
    ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • hpart n p q h (act (δ i) (𝟙 _) s) = 0 := by
  cases p with
  | zero => simp [hpart]
  | succ p =>
    simp only [hpart, hS, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have := alt_double_sum p (fun i j => single (mkT (S := S) (n := n) p q (by omega)
      (act (δ i) (𝟙 _) (act (δ j) (𝟙 _) s))) (1 : ℤ)) (fun i j hij => by
        rw [← act_comp, ← act_comp]
        have H : j ≤ Fin.castSucc i := by simpa [Fin.le_def] using hij
        rw [← δ_comp_δ'' H])
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_add, add_comm]

/-- Vertical faces twice vanish. -/
lemma vv_zero (n p q : ℕ) (h : p + q = n + 1) (s : cell S p (q + 1)) :
    ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • vpart n p q h (act (𝟙 _) (δ j) s) = 0 := by
  cases q with
  | zero => simp [vpart]
  | succ q =>
    simp only [vpart, vS, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have := alt_double_sum q (fun i j => single (mkT (S := S) (n := n) p q (by omega)
      (act (𝟙 _) (δ i) (act (𝟙 _) (δ j) s))) (1 : ℤ)) (fun i j hij => by
        rw [← act_comp, ← act_comp]
        have H : j ≤ Fin.castSucc i := by simpa [Fin.le_def] using hij
        rw [← δ_comp_δ'' H])
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_add, add_comm]

lemma dT_hS (n p q : ℕ) (h : p + q = n + 1) (s : cell S (p + 1) q) :
    dT S n (hS p q h s) = ((-1 : ℤ) ^ p) •
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • vpart n p q h (act (δ i) (𝟙 _) s) := by
  rw [hS, dT_sum_smul]
  dsimp only
  simp only [dTgen, smul_add, Finset.sum_add_distrib]
  rw [hh_zero n p q h s, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, mul_comm]

lemma dT_vS (n p q : ℕ) (h : p + q = n + 1) (s : cell S p (q + 1)) :
    dT S n (vS p q h s) =
      ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • hpart n p q h (act (𝟙 _) (δ j) s) := by
  rw [vS, dT_sum_smul]
  dsimp only
  simp only [dTgen, smul_add, Finset.sum_add_distrib]
  have h0 := vv_zero n p q h s
  rw [show ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • ((-1 : ℤ) ^ p) •
      vpart n p q h (act (𝟙 _) (δ j) s) = ((-1 : ℤ) ^ p) •
        ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • vpart n p q h (act (𝟙 _) (δ j) s) by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _, h0, smul_zero, add_zero]

/-- The two mixed composites agree. -/
lemma cross_eq (n p q : ℕ) (h : p + q = n) (s : cell S (p + 1) (q + 1)) :
    ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • vpart n p (q + 1) (by omega) (act (δ i) (𝟙 _) s) =
      ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • hpart n (p + 1) q (by omega) (act (𝟙 _) (δ j) s) := by
  simp only [hpart, vpart, hS, vS, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← act_comp, ← act_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- **The total differential squares to zero.** -/
theorem dT_dT (n : ℕ) (c : CT S (n + 2)) : dT S n (dT S (n + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', add_zero]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change dT S n (dT S (n + 1) (single (mkT p q h s) z)) = 0
    rw [dT_mkT, map_zsmul]
    suffices H : dT S n (dTgen (n + 1) p q h s) = 0 by rw [H, smul_zero]
    rw [dTgen, map_add, map_zsmul]
    cases p with
    | zero =>
      cases q with
      | zero => simp at h
      | succ q =>
        rw [show hpart (S := S) (n + 1) 0 (q + 1) h s = 0 from rfl,
          show vpart (S := S) (n + 1) 0 (q + 1) h s = vS 0 q (by simpa using h) s from rfl,
          map_zero, zero_add, dT_vS]
        simp [hpart]
    | succ p =>
      cases q with
      | zero =>
        rw [show hpart (S := S) (n + 1) (p + 1) 0 h s = hS p 0 (by simpa using h) s from rfl,
          show vpart (S := S) (n + 1) (p + 1) 0 h s = 0 from rfl, map_zero, smul_zero, add_zero,
          dT_hS]
        simp [vpart]
      | succ q =>
        have h' : p + q = n := by simp at h; omega
        rw [show hpart (S := S) (n + 1) (p + 1) (q + 1) h s = hS p (q + 1) (by omega) s from rfl,
          show vpart (S := S) (n + 1) (p + 1) (q + 1) h s = vS (p + 1) q (by omega) s from rfl,
          dT_hS, dT_vS, cross_eq n p q h' s, pow_succ]
        simp only [mul_neg, mul_one, neg_smul, add_neg_cancel]

/-! ### Naturality -/

/-- The map of total chains induced by a map of bisimplicial sets. -/
def CTmap {S' : Bis} (f : S ⟶ S') (n : ℕ) : CT S n →+ CT S' n :=
  mapDomain.addMonoidHom (M := ℤ) fun g => ⟨g.1, (f.app _).app _ g.2⟩

lemma CTmap_mkT {S' : Bis} (f : S ⟶ S') {n p q : ℕ} (h : p + q = n) (s : cell S p q) (z : ℤ) :
    CTmap f n (single (mkT p q h s) z) = single (mkT p q h ((f.app _).app _ s)) z := by
  simp [CTmap, mapDomain_single]

lemma CTmap_sum_smul {S' : Bis} (f : S ⟶ S') {ι : Type*} (t : Finset ι) {n : ℕ} (c : ι → ℤ)
    (g : ι → TG S n) :
    CTmap f n (∑ i ∈ t, c i • single (g i) 1) =
      ∑ i ∈ t, c i • single (⟨(g i).1, (f.app _).app _ (g i).2⟩ : TG S' n) 1 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  simp [CTmap, mapDomain_single]

lemma CTmap_dTgen {S' : Bis} (f : S ⟶ S') (n p q : ℕ) (h : p + q = n + 1) (s : cell S p q) :
    CTmap f n (dTgen n p q h s) = dTgen n p q h ((f.app _).app _ s) := by
  simp only [dTgen, map_add, map_zsmul]
  congr 1
  · cases p with
    | zero => simp [hpart]
    | succ p =>
      simp only [hpart, hS, CTmap_sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [act_natural]
  · congr 1
    cases q with
    | zero => simp [vpart]
    | succ q =>
      simp only [vpart, vS, CTmap_sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [act_natural]

lemma CTmap_dT {S' : Bis} (f : S ⟶ S') (n : ℕ) (c : CT S (n + 1)) :
    CTmap f n (dT S n c) = dT S' n (CTmap f (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add, map_add]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change CTmap f n (dT S n (single (mkT p q h s) z)) =
      dT S' n (CTmap f (n + 1) (single (mkT p q h s) z))
    rw [dT_mkT, CTmap_mkT, dT_mkT, map_zsmul, CTmap_dTgen]

end Diag

end StableAdams.EtaleHomotopyType
