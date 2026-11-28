module

public import StableAdams.AlgebraicTopology.Completion.StableRange.Basic
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.Additive
import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The kernel of the algebra map for a minimal simplicial vector space over the prime field

Let `R` be a field all of whose elements are rational (images of `ℚ`) (`R = ℚ` or
`ULift ℚ`), and `G` a simplicial `R`-module with `G_j = 0` for `j ≤ c`.

* `mem_spanE`: degreewise, `ker (eps) = I²` is spanned by the elements
  `E(p, q) = [p + q] - [p] - [q] + [0]` (the additive map `x ↦ [x] - [0]` modulo these is
  `R`-linear because `R` is the prime field);
* `E(p, q)` with `p, q ∈ G_{c+1}` is the zeroth face of the normalized simplex
  `E(s₀ p, s₀ q) - E(s₀ p, s₁ q)` of the kernel;
* **`subsingleton_kerS_homology_of_minimal`**: `H_k(N (kerS G)) = 0` for every `k ≤ c + 1`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology

/-! ### The elements `E(p, q)` -/

section E

variable {R : Type u} [CommRing R] {A : Type u} [AddCommGroup A]

/-- `E(p, q) = [p + q] - [p] - [q] + [0]`, i.e. `([p] - [0]) ([q] - [0])` in the group algebra. -/
def E (p q : A) : A →₀ R :=
  single (p + q) 1 - single p 1 - single q 1 + single 0 1

lemma aug_E (p q : A) : aug R (E (R := R) p q) = 0 := by
  simp only [E, sub_eq_add_neg, ← neg_one_smul R (single _ (1 : R)), aug_add, aug_smul,
    aug_single]
  ring

lemma evalSum_E [Module R A] (p q : A) : evalSum (E (R := R) p q) = 0 := by
  simp only [E, sub_eq_add_neg, ← neg_one_smul R (single _ (1 : R)), evalSum_add, evalSum_smul,
    evalSum_single, one_smul, smul_zero, add_zero]
  rw [neg_one_smul, neg_one_smul]
  abel

lemma E_zero_left (q : A) : E (R := R) 0 q = 0 := by
  simp [E]

lemma E_zero_right (p : A) : E (R := R) p 0 = 0 := by
  simp [E]

lemma mapDomain_E [Module R A] {B : Type u} [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (p q : A) :
    mapDomain f (E (R := R) p q) = E (f p) (f q) := by
  simp only [E, mapDomain_add, mapDomain_sub, mapDomain_single, map_add, map_zero]

variable (R) in
/-- The span of the elements `E(p, q)`. -/
def spanE (A : Type u) [AddCommGroup A] : Submodule R (A →₀ R) :=
  Submodule.span R (Set.range fun pq : A × A => E (R := R) pq.1 pq.2)

end E

section Span

variable {R : Type u} [Field R] (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
  {A : Type u} [AddCommGroup A] [Module R A]

include hR in
/-- **Over the prime field, `ker ε ∩ ker (Σ) = I²` is spanned by the `E(p, q)`.** -/
theorem mem_spanE (w : A →₀ R) (h1 : aug R w = 0) (h2 : evalSum w = 0) :
    w ∈ spanE R A := by
  set S := spanE R A
  have hE : ∀ p q : A, S.mkQ (E (R := R) p q) = 0 := fun p q =>
    (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨(p, q), rfl⟩)
  let φ : A →+ (A →₀ R) ⧸ S :=
    { toFun := fun x => S.mkQ (single x 1 - single 0 1)
      map_zero' := by simp
      map_add' := fun x y => by
        have := hE x y
        simp only [E, map_add, map_sub] at this
        simp only [map_sub]
        rw [← sub_eq_zero, ← this]
        abel }
  have hφ : ∀ x : A, φ x = S.mkQ (single x 1 - single 0 1) := fun _ => rfl
  have hlin : ∀ (c : R) (x : A), φ (c • x) = c • φ x := by
    intro c x
    obtain ⟨q, rfl⟩ := hR c
    exact map_ratCast_smul φ R R q x
  have key : ∀ v : A →₀ R,
      S.mkQ v = φ (evalSum v) + aug R v • S.mkQ (single 0 1) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp [evalSum_zero, aug]
    | add v v' hv hv' =>
      rw [map_add, hv, hv', evalSum_add, map_add, aug_add, add_smul]
      abel
    | single x c =>
      rw [evalSum_single, aug_single, hlin, hφ, ← smul_add, map_sub, sub_add_cancel,
        ← map_smul, smul_single, smul_eq_mul, mul_one]
  have : S.mkQ w = 0 := by
    rw [key, h1, h2, map_zero, zero_smul, add_zero]
  exact (Submodule.Quotient.mk_eq_zero S).1 this

end Span

/-! ### Minimal simplicial modules -/

section Minimal

variable {R : Type u} [CommRing R] (G : SimplicialObject (ModuleCat.{u} R))

/-- An element of the kernel from a formal combination with vanishing augmentation and sum. -/
def mkK {n : SimplexCategoryᵒᵖ} (w : G.obj n →₀ R) (h1 : aug R w = 0) (h2 : evalSum w = 0) :
    (kerS G).obj n :=
  ⟨⟨w, (mem_Vsub R w).2 h1⟩, h2⟩

/-- The underlying formal combination of an element of the kernel. -/
def kval {n : SimplexCategoryᵒᵖ} (w : (kerS G).obj n) : G.obj n →₀ R :=
  (show Vsub R (G.obj n) from w.1).1

lemma kval_mem {n : SimplexCategoryᵒᵖ} (w : (kerS G).obj n) : kval G w ∈ Vsub R (G.obj n) :=
  (show Vsub R (G.obj n) from w.1).2

lemma evalSum_kval {n : SimplexCategoryᵒᵖ} (w : (kerS G).obj n) : evalSum (kval G w) = 0 :=
  w.2

@[simp] lemma kval_mkK {n : SimplexCategoryᵒᵖ} (w : G.obj n →₀ R) (h1 : aug R w = 0)
    (h2 : evalSum w = 0) : kval G (mkK G w h1 h2) = w := rfl

lemma kerS_ext {n : SimplexCategoryᵒᵖ} {a b : (kerS G).obj n} (h : kval G a = kval G b) :
    a = b :=
  Subtype.ext (Subtype.ext h)

lemma kerS_δ_val_val {n : ℕ} (i : Fin (n + 2)) (w : (kerS G) _⦋n + 1⦌) :
    kval G (((kerS G).δ i).hom w) = mapDomain (G.δ i).hom (kval G w) := rfl

variable {G}

lemma kerS_subsingleton_of {n : SimplexCategoryᵒᵖ} (h : ∀ x : G.obj n, x = 0) :
    Subsingleton ((kerS G).obj n) := by
  refine ⟨fun a b => kerS_ext G ?_⟩
  have hz : ∀ w : (kerS G).obj n, kval G w = 0 := by
    intro w
    have h1 := (mem_Vsub R _).1 (kval_mem G w)
    set v := kval G w
    have hv : v = single 0 (v 0) := by
      ext x
      rw [h x, single_eq_same]
    rw [hv, aug_single] at h1
    rw [hv, h1, single_zero]
  rw [hz a, hz b]

lemma homology_subsingleton_of_X {C : HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)}
    (k : ℕ) (h : Subsingleton (C.X k)) : Subsingleton (C.homology k) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx, rfl⟩ := cls_surjective C k a
  obtain ⟨x', hx', rfl⟩ := cls_surjective C k b
  exact cls_congr C k (Subsingleton.elim x x') hx hx'

lemma moore_X_subsingleton {H : SimplicialObject (ModuleCat.{u} R)} (k : ℕ)
    (h : Subsingleton (H _⦋k⦌)) : Subsingleton ((moore H).X k) :=
  ⟨fun _ _ => mooreIncl_injective H k (Subsingleton.elim _ _)⟩

/-- The normalized simplex `E(s₀ p, s₀ q) - E(s₀ p, s₁ q)` bounding `E(p, q)`. -/
def bdryE {c : ℕ} (p q : G _⦋c + 1⦌) : G _⦋c + 2⦌ →₀ R :=
  E ((G.σ 0).hom p) ((G.σ 0).hom q) - E ((G.σ 0).hom p) ((G.σ 1).hom q)

lemma aug_bdryE {c : ℕ} (p q : G _⦋c + 1⦌) : aug R (bdryE p q) = 0 := by
  rw [bdryE, sub_eq_add_neg, ← neg_one_smul R, aug_add, aug_smul, aug_E, aug_E, mul_zero,
    add_zero]

lemma evalSum_bdryE {c : ℕ} (p q : G _⦋c + 1⦌) : evalSum (bdryE p q) = 0 := by
  rw [bdryE, sub_eq_add_neg, ← neg_one_smul R, evalSum_add, evalSum_smul, evalSum_E, evalSum_E,
    smul_zero, add_zero]

variable {c : ℕ} (hmin : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0)
include hmin

omit hmin in
lemma faces_zero_of_minimal' (hc : ∀ x : G _⦋c⦌, x = 0) (p : G _⦋c + 1⦌) :
    ∀ i : Fin (c + 2), (G.δ i).hom p = 0 := fun _ => hc _

/-- Faces of `bdryE p q`: the zeroth face is `E(p, q)`, the others vanish. -/
lemma δ_bdryE_zero (p q : G _⦋c + 1⦌) :
    mapDomain (G.δ 0).hom (bdryE p q) = E (R := R) p q := by
  have hq := faces_zero_of_minimal' (hmin c le_rfl) q
  rw [bdryE, mapDomain_sub, mapDomain_E, mapDomain_E]
  have h00 : (G.δ 0).hom ((G.σ 0).hom p) = p := by
    have := StableAdams.ArithmeticFractureSquare.SimplicialModel.δ_σ_self (G := G) (0 : Fin (c + 2)) p
    simpa using this
  have h00' : (G.δ 0).hom ((G.σ 0).hom q) = q := by
    have := StableAdams.ArithmeticFractureSquare.SimplicialModel.δ_σ_self (G := G) (0 : Fin (c + 2)) q
    simpa using this
  have h01 : (G.δ 0).hom ((G.σ 1).hom q) = 0 :=
    BKCompleteness.δ_σ_eq_zero q hq 1 0
      (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_one]; omega))
      (Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_zero, Fin.val_one]; omega))
  rw [h00, h00', h01, E_zero_right, sub_zero]

omit hmin in
lemma δ_bdryE_one (p q : G _⦋c + 1⦌) : mapDomain (G.δ 1).hom (bdryE p q) = 0 := by
  rw [bdryE, mapDomain_sub, mapDomain_E, mapDomain_E]
  have h10 : ∀ x : G _⦋c + 1⦌, (G.δ 1).hom ((G.σ 0).hom x) = x := fun x => by
    have := StableAdams.ArithmeticFractureSquare.SimplicialModel.δ_σ_succ (G := G) (0 : Fin (c + 2)) x
    simpa using this
  have h11 : (G.δ 1).hom ((G.σ 1).hom q) = q := by
    have := StableAdams.ArithmeticFractureSquare.SimplicialModel.δ_σ_self (G := G) (1 : Fin (c + 2)) q
    have e : (1 : Fin (c + 2)).castSucc = 1 := by simp
    rw [e] at this
    exact this
  rw [h10, h10, h11, sub_self]

lemma δ_bdryE_ge (p q : G _⦋c + 1⦌) (j : Fin (c + 1)) :
    mapDomain (G.δ j.succ.succ).hom (bdryE p q) = 0 := by
  have hp := faces_zero_of_minimal' (hmin c le_rfl) p
  have hq := faces_zero_of_minimal' (hmin c le_rfl) q
  rw [bdryE, mapDomain_sub, mapDomain_E, mapDomain_E]
  have h0 : ∀ x : G _⦋c + 1⦌, (∀ i : Fin (c + 2), (G.δ i).hom x = 0) →
      (G.δ j.succ.succ).hom ((G.σ 0).hom x) = 0 := fun x hx =>
    BKCompleteness.δ_σ_eq_zero x hx 0 _
      (Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero]; omega))
      (Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_zero]; omega))
  rw [h0 p hp, E_zero_left, E_zero_left, sub_zero]

/-- `E(p, q)` (an element of the kernel in degree `c + 1`) is a normalized boundary. -/
lemma E_isBoundary (p q : G _⦋c + 1⦌) :
    ∃ v : (kerS G) _⦋c + 2⦌, (∀ i : Fin (c + 2), ((kerS G).δ i.succ).hom v = 0) ∧
      ((kerS G).δ 0).hom v = mkK G (E p q) (aug_E p q) (evalSum_E p q) := by
  refine ⟨mkK G (bdryE p q) (aug_bdryE p q) (evalSum_bdryE p q), fun i => ?_, ?_⟩
  · refine kerS_ext G ?_
    rw [kerS_δ_val_val]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact δ_bdryE_one p q
    · exact δ_bdryE_ge hmin p q j
  · refine kerS_ext G ?_
    rw [kerS_δ_val_val]
    exact δ_bdryE_zero hmin p q

end Minimal

/-! ### Acyclicity of the kernel in degrees `≤ c + 1` -/

section Vanishing

variable {R : Type u} [Field R] (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
  {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ} (hmin : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0)

include hR hmin in
/-- Every degree-`(c+1)` element of the kernel is a normalized boundary. -/
theorem kerS_isBoundary (y : (kerS G) _⦋c + 1⦌) :
    ∃ v : (kerS G) _⦋c + 2⦌, (∀ i : Fin (c + 2), ((kerS G).δ i.succ).hom v = 0) ∧
      ((kerS G).δ 0).hom v = y := by
  let L : (kerS G) _⦋c + 1⦌ →ₗ[R] (G _⦋c + 1⦌ →₀ R) :=
    (Vsub R (G _⦋c + 1⦌)).subtype ∘ₗ (LinearMap.ker ((eps G).app (op ⦋c + 1⦌)).hom).subtype
  have hL : Function.Injective L := fun a b h => kerS_ext G h
  let Bd : Submodule R ((kerS G) _⦋c + 1⦌) :=
    { carrier := {y | ∃ v : (kerS G) _⦋c + 2⦌,
        (∀ i : Fin (c + 2), ((kerS G).δ i.succ).hom v = 0) ∧ ((kerS G).δ 0).hom v = y}
      add_mem' := by
        rintro a b ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
        exact ⟨v + v', fun i => by rw [map_add, hv, hv', add_zero], map_add _ _ _⟩
      zero_mem' := ⟨0, fun i => map_zero _, map_zero _⟩
      smul_mem' := by
        rintro r a ⟨v, hv, rfl⟩
        exact ⟨r • v, fun i => by rw [map_smul, hv, smul_zero], map_smul _ _ _⟩ }
  have hspan : spanE R (G _⦋c + 1⦌) ≤ Bd.map L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact ⟨mkK G (E p q) (aug_E p q) (evalSum_E p q), E_isBoundary hmin p q, rfl⟩
  have hy : L y ∈ spanE R (G _⦋c + 1⦌) :=
    mem_spanE hR _ ((mem_Vsub R _).1 (kval_mem G y)) (evalSum_kval G y)
  obtain ⟨b, hb, hbL⟩ := hspan hy
  rw [hL hbL] at hb
  exact hb

include hR hmin in
/-- **Minimal case**: if `G_j = 0` for `j ≤ c`, the kernel `kerS G` of the linear algebra map has
vanishing Moore homology in every degree `k ≤ c + 1`. -/
theorem subsingleton_kerS_homology_of_minimal (k : ℕ) (hk : k ≤ c + 1) :
    Subsingleton ((moore (kerS G)).homology k) := by
  rcases Nat.lt_or_ge k (c + 1) with h | h
  · exact homology_subsingleton_of_X k
      (moore_X_subsingleton k (kerS_subsingleton_of (hmin k (by omega))))
  · obtain rfl : k = c + 1 := le_antisymm hk h
    exact (subsingleton_homology_succ_iff c).2 fun y _ => kerS_isBoundary hR hmin y

end Vanishing

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange
