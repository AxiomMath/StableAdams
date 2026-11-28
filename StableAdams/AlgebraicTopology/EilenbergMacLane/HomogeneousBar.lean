module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.DiscreteGroup
public import Aesop.BuiltinRules
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The homogeneous bar construction of an abelian group

For an abelian group `A` (the discrete topology plays no role in the simplicial constructions):

* `E A` is the homogeneous simplicial set, `(E A)_q = A^{q+1} = (Fin (q+1) → A)`, with
  structure maps given by precomposition, so faces delete an entry and degeneracies repeat one
  (`E_δ`, `E_σ`);
* `BM A` is the simplicial `ℤ`-module `q ↦ A^{q+1} / Δ(A)`, the quotient by the diagonal
  (constant tuples), and `B A = U (BM A)` its underlying simplicial set; the quotient map
  `quot A : E A ⟶ B A` is levelwise surjective, and two homogeneous tuples have the same image
  exactly when they differ by a simultaneous translation (`quot_eq_iff`), so `B A` is the quotient
  of `E A` by the diagonal translation action;
* consecutive differences give a simplicial isomorphism `barIso A : B A ≅ ND (Multiplicative A)`
  with the inhomogeneous (right-action) nerve `Bar.ND`, whose labels are
  `a_{i+1} - a_i` (`labels_barIso_hom`); its inverse is given by partial sums
  (`barIso_inv_app`).
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.HomogeneousBar

open StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.SimplicialModel

variable (A : Type u) [AddCommGroup A]

set_option linter.unusedSectionVars false

/-! ### The homogeneous simplicial set -/

/-- **The homogeneous simplicial set** `E_q A = A^{q+1}`, structure maps by precomposition. -/
def E : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → A
  map f := TypeCat.ofHom fun x => x ∘ f.unop.toOrderHom
  map_id n := by ext; rfl
  map_comp f g := by ext; rfl

variable {A}

lemma E_map_apply {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : (E A).obj m) :
    (E A).map f x = x ∘ f.unop.toOrderHom := rfl

/-- Faces of `E A` delete an entry. -/
lemma E_δ {q : ℕ} (i : Fin (q + 2)) (x : (E A) _⦋q + 1⦌) :
    (E A).δ i x = x ∘ i.succAbove := rfl

/-- Degeneracies of `E A` repeat an entry. -/
lemma E_σ {q : ℕ} (i : Fin (q + 1)) (x : (E A) _⦋q⦌) :
    (E A).σ i x = x ∘ i.predAbove := rfl

variable (A)

/-! ### The quotient by simultaneous translation -/

/-- The diagonal `Δ(A) ⊆ A^k` of constant tuples. -/
def diag (k : Type) : Submodule ℤ (k → A) :=
  LinearMap.range (LinearMap.pi fun _ : k => (LinearMap.id : A →ₗ[ℤ] A))

variable {A}

lemma mem_diag {k : Type} (x : k → A) : x ∈ diag A k ↔ ∃ a : A, ∀ i, x i = a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun _ => rfl⟩
  · rintro ⟨a, h⟩
    exact ⟨a, funext fun i => (h i).symm⟩

lemma diag_le_comap {k l : Type} (f : k → l) :
    diag A l ≤ (diag A k).comap (LinearMap.funLeft ℤ A f) := by
  intro x hx
  obtain ⟨a, ha⟩ := (mem_diag x).1 hx
  exact (mem_diag _).2 ⟨a, fun i => ha (f i)⟩

variable (A)

/-- **The translation quotient as a simplicial `ℤ`-module**, `q ↦ A^{q+1} / Δ(A)`. -/
noncomputable def BM : SimplicialObject (ModuleCat.{u} ℤ) where
  obj n := ModuleCat.of ℤ ((Fin (n.unop.len + 1) → A) ⧸ diag A (Fin (n.unop.len + 1)))
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ (LinearMap.funLeft ℤ A f.unop.toOrderHom)
    (diag_le_comap _))
  map_id _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))
  map_comp _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

/-- **The translation quotient** `B_• A`, the underlying simplicial set of `BM A`. -/
noncomputable abbrev B : SSet.{u} := U (BM A)

/-- The quotient map `E A ⟶ B A`. -/
noncomputable def quot : E A ⟶ B A where
  app n := TypeCat.ofHom fun (x : Fin (n.unop.len + 1) → A) =>
    (Submodule.Quotient.mk x : (BM A).obj n)
  naturality m n f := by ext; rfl

variable {A}

lemma quot_surjective (n : SimplexCategoryᵒᵖ) : Function.Surjective ((quot A).app n) :=
  fun z => Submodule.Quotient.mk_surjective (diag A (Fin (n.unop.len + 1))) z

/-- **`B A` is the quotient of `E A` by simultaneous translation.** -/
lemma quot_eq_iff {n : SimplexCategoryᵒᵖ} (x y : Fin (n.unop.len + 1) → A) :
    (quot A).app n x = (quot A).app n y ↔ ∃ a : A, y = fun i => x i + a := by
  change (Submodule.Quotient.mk x : (Fin _ → A) ⧸ diag A _) = Submodule.Quotient.mk y ↔ _
  rw [Submodule.Quotient.eq, mem_diag]
  constructor
  · rintro ⟨a, h⟩
    refine ⟨-a, funext fun i => ?_⟩
    have := h i
    simp only [Pi.sub_apply] at this
    rw [← this]; abel
  · rintro ⟨a, rfl⟩
    exact ⟨-a, fun i => by simp⟩

/-! ### Consecutive differences: the inhomogeneous nerve -/

/-- The string in `SingleObj (Multiplicative A)ᵐᵒᵖ` of a homogeneous tuple: the arrow `a ⟶ b`
carries `x b - x a`. -/
def diffArrows {q : ℕ} (x : Fin (q + 1) → A) :
    ComposableArrows (SingleObj (Multiplicative A)ᵐᵒᵖ) q where
  obj _ := SingleObj.star _
  map {a b} _ := (show (Multiplicative A)ᵐᵒᵖ from
    MulOpposite.op (Multiplicative.ofAdd (x b - x a)))
  map_id a := by
    change MulOpposite.op (Multiplicative.ofAdd (x a - x a)) = 1
    simp
  map_comp {a b c} _ _ := by
    change MulOpposite.op (Multiplicative.ofAdd (x c - x a)) =
      MulOpposite.op (Multiplicative.ofAdd (x c - x b)) *
        MulOpposite.op (Multiplicative.ofAdd (x b - x a))
    rw [← MulOpposite.op_mul, ← ofAdd_add]
    congr 2
    abel

lemma nArr_diffArrows {q : ℕ} (x : Fin (q + 1) → A) (a b : Fin (q + 1)) (h : a ≤ b) :
    nArr (diffArrows x) a b h = Multiplicative.ofAdd (x b - x a) := rfl

lemma labels_diffArrows {q : ℕ} (x : Fin (q + 1) → A) (i : Fin q) :
    labels (diffArrows x) i = Multiplicative.ofAdd (x i.succ - x i.castSucc) := rfl

/-- Consecutive differences, `E A ⟶ ND (Multiplicative A)`. -/
def diffE : E A ⟶ ND (Multiplicative A) where
  app n := TypeCat.ofHom fun x => diffArrows x
  naturality m n f := by
    ext x
    exact ext_labels (funext fun i => rfl)

lemma diffE_translate {n : SimplexCategoryᵒᵖ} (x : (E A).obj n) (a : A) :
    (diffE (A := A)).app n (fun i => x i + a) = (diffE (A := A)).app n x := by
  refine ext_labels (funext fun i => ?_)
  change Multiplicative.ofAdd (x i.succ + a - (x i.castSucc + a)) =
    Multiplicative.ofAdd (x i.succ - x i.castSucc)
  congr 1; abel

/-- The levelwise map `B A → ND (Multiplicative A)` of consecutive differences. -/
noncomputable def diffB (n : SimplexCategoryᵒᵖ) : (B A).obj n → (ND (Multiplicative A)).obj n :=
  fun z => Quotient.liftOn' z (fun x => (diffE (A := A)).app n x) fun x y h => by
    have h' : (quot A).app n x = (quot A).app n y := Quotient.sound' h
    obtain ⟨a, rfl⟩ := (quot_eq_iff x y).1 h'
    exact (diffE_translate x a).symm

lemma diffB_quot {n : SimplexCategoryᵒᵖ} (x : (E A).obj n) :
    diffB n ((quot A).app n x) = (diffE (A := A)).app n x := rfl

/-- The partial sums of a string: the homogeneous tuple `i ↦ g_0 + ⋯ + g_{i-1}`. -/
def partialSums {q : ℕ} (s : ComposableArrows (SingleObj (Multiplicative A)ᵐᵒᵖ) q) :
    Fin (q + 1) → A :=
  fun i => Multiplicative.toAdd (nArr s 0 i (Fin.zero_le _))

lemma diffArrows_partialSums {q : ℕ} (s : ComposableArrows (SingleObj (Multiplicative A)ᵐᵒᵖ) q) :
    diffArrows (partialSums s) = s := by
  refine ext_labels (funext fun i => ?_)
  rw [labels_diffArrows]
  unfold partialSums labels
  rw [nArr_trans s (Fin.zero_le i.castSucc) Fin.castSucc_lt_succ.le]
  simp

lemma diffB_injective (n : SimplexCategoryᵒᵖ) : Function.Injective (diffB (A := A) n) := by
  intro z w h
  obtain ⟨x, rfl⟩ := quot_surjective n z
  obtain ⟨y, rfl⟩ := quot_surjective n w
  rw [diffB_quot, diffB_quot] at h
  refine (quot_eq_iff x y).2 ⟨y 0 - x 0, funext fun i => ?_⟩
  have hi := congrArg (fun s => Multiplicative.toAdd (nArr s 0 i (Fin.zero_le _))) h
  change x i - x 0 = y i - y 0 at hi
  rw [← sub_add_cancel (y i) (y 0), ← hi]
  abel

lemma diffB_surjective (n : SimplexCategoryᵒᵖ) : Function.Surjective (diffB (A := A) n) :=
  fun s => ⟨(quot A).app n (partialSums s), diffArrows_partialSums s⟩

/-- The simplicial map `B A ⟶ ND (Multiplicative A)` of consecutive differences. -/
noncomputable def diffMap : B A ⟶ ND (Multiplicative A) where
  app n := TypeCat.ofHom (diffB n)
  naturality m n f := by
    ext z
    obtain ⟨x, rfl⟩ := quot_surjective m z
    exact congrArg (fun φ => φ x) ((diffE (A := A)).naturality f)

instance isIso_diffMap : IsIso (diffMap (A := A)) := by
  have : ∀ n, IsIso ((diffMap (A := A)).app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨diffB_injective n, diffB_surjective n⟩
  exact NatIso.isIso_of_isIso_app _

variable (A) in
/-- **`B_• A ≅ A^•`**: consecutive differences identify the translation quotient with the
inhomogeneous nerve `ND (Multiplicative A)`. -/
noncomputable def barIso : B A ≅ ND (Multiplicative A) := asIso diffMap

lemma barIso_hom : (barIso A).hom = diffMap := rfl

/-- The labels of the image of a homogeneous tuple are its consecutive differences. -/
lemma labels_barIso_hom {q : ℕ} (x : Fin (q + 1) → A) (i : Fin q) :
    labels ((barIso A).hom.app (op ⦋q⦌) ((quot A).app (op ⦋q⦌) x)) i =
      Multiplicative.ofAdd (x i.succ - x i.castSucc) := rfl

/-- The inverse of `barIso` sends an inhomogeneous simplex to the class of its partial sums. -/
lemma barIso_inv_app {q : ℕ} (s : (ND (Multiplicative A)) _⦋q⦌) :
    (barIso A).inv.app (op ⦋q⦌) s = (quot A).app (op ⦋q⦌) (partialSums s) := by
  have h : (barIso A).hom.app (op ⦋q⦌) ((quot A).app (op ⦋q⦌) (partialSums s)) = s :=
    diffArrows_partialSums s
  nth_rewrite 1 [← h]
  exact congrArg (fun φ => φ ((quot A).app (op ⦋q⦌) (partialSums s)))
    (((barIso A).app (op ⦋q⦌)).hom_inv_id)

lemma partialSums_apply {q : ℕ} (s : (ND (Multiplicative A)) _⦋q⦌) (i : Fin (q + 1)) :
    partialSums s i = Multiplicative.toAdd (nArr s 0 i (Fin.zero_le _)) := rfl

end StableAdams.ArithmeticFractureSquare.HomogeneousBar
