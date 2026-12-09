module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMapFunctoriality
public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Γ-space `E𝓑𝒜` of a graded algebraic permutative category

`𝐧 ↦ ∐_{I ∈ ℕⁿ} E(Δ ∘ N 𝒜_I)`,

pointed at the unique point of the `I = 0` summand `E(Δ ∘ N 𝒜_0) = E(B) = ∗`, with a based map
`d : 𝐦 → 𝐧` acting on the `I`-summand by `E` of the May map `(F_d, H_d)` into the `d_* I`-summand,
is a Γ-space, and the projection to the grading is a map to the Γ-space `𝒩`. Here Γ-space means
`StableAdams.GammaSpaceHomotopyTheory.GammaSpace` / `StableAdams.GammaSpaceHomotopyTheory.GammaSpaceOverNat`.

`E` is only required to be a functor on all (unbased) maps of simplicial schemes: the May maps need
not preserve the chosen basepoint objects (the block permutation labels are nontrivial), and only
the global basepoint, in the `I = 0` summand, is used.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

/-! ### Based maps of finite pointed sets as pointed maps of indices -/

/-- A based map `X → Y` as a map of nonzero indices to `Option`. -/
def toPtMap {X Y : FinPt} (f : X ⟶ Y) : PtMap X.n Y.n := fun t =>
  if h : f.toFun t.succ = 0 then none else some ((f.toFun t.succ).pred h)

lemma toPtMap_eq_some {X Y : FinPt} (f : X ⟶ Y) (t : Fin X.n) (u : Fin Y.n) :
    toPtMap f t = some u ↔ f.toFun t.succ = u.succ := by
  unfold toPtMap
  split_ifs with h
  · simp only [false_iff]; rw [h]; exact (Fin.succ_ne_zero u).symm
  · rw [Option.some_inj]
    constructor
    · rintro rfl; simp
    · intro e; simp [e]

lemma toPtMap_eq_none {X Y : FinPt} (f : X ⟶ Y) (t : Fin X.n) : toPtMap f t = none ↔ f.toFun t.succ = 0 := by
  unfold toPtMap; split_ifs with h <;> simp [h]

lemma toPtMap_id (X : FinPt) : toPtMap (𝟙 X) = PtMap.id X.n := by
  funext t
  rw [show PtMap.id X.n t = some t from rfl, toPtMap_eq_some]; rfl

lemma toPtMap_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toPtMap (f ≫ g) = (toPtMap f).comp (toPtMap g) := by
  funext t
  show toPtMap (f ≫ g) t = (toPtMap f t).bind (toPtMap g)
  cases hft : toPtMap f t with
  | none =>
    rw [toPtMap_eq_none] at hft
    rw [Option.bind_none, toPtMap_eq_none]
    show g.toFun (f.toFun t.succ) = 0
    rw [hft, g.map_zero]
  | some u =>
    rw [toPtMap_eq_some] at hft
    rw [Option.bind_some]
    show toPtMap (f ≫ g) t = toPtMap g u
    cases hgu : toPtMap g u with
    | none =>
      rw [toPtMap_eq_none] at hgu ⊢
      show g.toFun (f.toFun t.succ) = 0
      rw [hft, hgu]
    | some v =>
      rw [toPtMap_eq_some] at hgu ⊢
      show g.toFun (f.toFun t.succ) = v.succ
      rw [hft, hgu]

/-- The grading on nonzero indices of a vector `a ∈ ℕⁿ`. -/
def vecI {X : FinPt} (a : MonoidGamma.Vec ℕ X) : Fin X.n → ℕ := fun t => a.1 t.succ

lemma vecI_push {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    imgGrading (vecI a) (toPtMap f) = vecI (MonoidGamma.push f a) := by
  funext u
  show ∑ t ∈ (toPtMap f).pre {u}, a.1 t.succ = (MonoidGamma.push f a).1 u.succ
  rw [MonoidGamma.push_apply_ne _ _ (Fin.succ_ne_zero u)]
  symm
  refine Finset.sum_bij' (fun t ht => t.pred (by
      rintro rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, FinPt.Hom.map_zero] at ht
      exact Fin.succ_ne_zero u ht.symm)) (fun t _ => t.succ) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [PtMap.mem_pre]
    exact ⟨u, Finset.mem_singleton_self u, (toPtMap_eq_some f _ u).2 (by simpa using ht)⟩
  · intro t ht
    rw [PtMap.mem_pre] at ht
    obtain ⟨v, hv, hfv⟩ := ht
    rw [Finset.mem_singleton] at hv
    subst hv
    simpa using (toPtMap_eq_some f t v).1 hfv
  · intro t _; simp
  · intro t _; simp
  · intro t _; simp

/-- The zero grading vector. -/
def zv (X : FinPt) : MonoidGamma.Vec ℕ X := ⟨fun _ => 0, rfl⟩

lemma ptVec_point (X : FinPt) : (MonoidGamma.ptVec ℕ X).point = zv X := rfl

/-! ### The pieces of the Γ-space -/


variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (E : (SimplexCategoryᵒᵖ ⥤ Over B) ⥤ SSet.{0})

/-- The constant terminal simplicial scheme `B`. -/
noncomputable abbrev ptSimp : SimplexCategoryᵒᵖ ⥤ Over B := (Functor.const SimplexCategoryᵒᵖ).obj (𝟙_ (Over B))

/-- In grading zero the diagonal action nerve is degreewise terminal. -/
noncomputable def isTerminal_diagN_zero {n : ℕ} (s : SimplexCategoryᵒᵖ) :
    IsTerminal ((diagN P (fun _ : Fin n => 0)).obj s) :=
  isTerminal_tensor (P.isTerminal_OIS_zero s Finset.univ)
    (IsTerminal.ofUniqueHom (fun Z => Pi.lift fun _ => (P.isTerminal_KI_zero).from Z)
      (fun Z f => Pi.hom_ext _ _ fun _ => (P.isTerminal_KI_zero).hom_ext _ _))

/-- In grading zero the diagonal action nerve is the constant terminal simplicial scheme. -/
noncomputable def diagNZeroIso (n : ℕ) : diagN P (fun _ : Fin n => 0) ≅ ptSimp :=
  NatIso.ofComponents (fun s => (isTerminal_diagN_zero P s).uniqueUpToIso isTerminalTensorUnit)
    (fun _ => isTerminalTensorUnit.hom_ext _ _)

variable {E} (hE : ∀ k, Unique ((E.obj (ptSimp (B := B))).obj k))

variable (E)

/-- The map of nerves induced by a based map `f` on the `a`-summand. -/
noncomputable def gammaPiece {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    diagN P (vecI a) ⟶ diagN P (vecI (MonoidGamma.push f a)) :=
  diagMap P (vecI a) (toPtMap f) ≫ eqToHom (congrArg (diagN P) (vecI_push f a))

/-- Functoriality of the pieces, in a form stable under substitution. -/
lemma diag_id_gen {m : ℕ} (I : Fin m → ℕ) (d : PtMap m m) (hd : d = PtMap.id m) (h : imgGrading I d = I) :
    diagMap P I d ≫ eqToHom (congrArg (diagN P) h) = 𝟙 _ := by
  subst hd
  rw [diagMap_id, eqToHom_trans, eqToHom_refl]

lemma diag_comp_gen {m n p : ℕ} (I : Fin m → ℕ) (d₁ : PtMap m n) (d₂ : PtMap n p) (d₃ : PtMap m p)
    (h₃ : d₃ = d₁.comp d₂) (J : Fin n → ℕ) (hJ : imgGrading I d₁ = J) (K : Fin p → ℕ)
    (hK : imgGrading J d₂ = K) (hK' : imgGrading I d₃ = K) :
    diagMap P I d₁ ≫ eqToHom (congrArg (diagN P) hJ) ≫ diagMap P J d₂ ≫
        eqToHom (congrArg (diagN P) hK) =
      diagMap P I d₃ ≫ eqToHom (congrArg (diagN P) hK') := by
  subst h₃ hJ hK
  rw [eqToHom_refl, Category.id_comp, ← Category.assoc, diagMap_comp, Category.assoc, eqToHom_trans]

lemma push_zv {X Y : FinPt} (f : X ⟶ Y) : MonoidGamma.push f (zv X) = zv Y :=
  ((MonoidGamma.pointedFunctor ℕ).map f).map_point

lemma piece_id (X : FinPt) (a : MonoidGamma.Vec ℕ X) :
    gammaPiece P (𝟙 X) a ≫ eqToHom (congrArg (fun a => diagN P (vecI a)) (MonoidGamma.push_id a)) = 𝟙 _ := by
  rw [gammaPiece, Category.assoc, eqToHom_trans]
  exact diag_id_gen P _ _ (toPtMap_id X) ((vecI_push (𝟙 X) a).trans (congrArg vecI (MonoidGamma.push_id a)))

lemma piece_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (a : MonoidGamma.Vec ℕ X) :
    gammaPiece P (f ≫ g) a ≫ eqToHom (congrArg (fun a => diagN P (vecI a)) (MonoidGamma.push_comp f g a)) =
      gammaPiece P f a ≫ gammaPiece P g (MonoidGamma.push f a) := by
  rw [gammaPiece, gammaPiece, gammaPiece, Category.assoc, eqToHom_trans, Category.assoc]
  exact (diag_comp_gen P (vecI a) (toPtMap f) (toPtMap g) (toPtMap (f ≫ g)) (toPtMap_comp f g)
    (vecI (MonoidGamma.push f a)) (vecI_push f a) (vecI (MonoidGamma.push g (MonoidGamma.push f a)))
    (vecI_push g _) ((vecI_push (f ≫ g) a).trans (congrArg vecI (MonoidGamma.push_comp f g a)))).symm

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
