module

public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.UniverseZero.Basic
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict multiplication of a reduced Barratt–Eccles algebra

For a `T`-algebra `C` (`T = ReducedFreeAlgebraMonad.FreeE.Tmonad`, the reduced free Barratt–Eccles
algebra monad on pointed simplicial sets), the *identity* operations `id_r ∈ E(r)` (identity
permutation in every coordinate, `RelativeCategoryHammocks.identityList`) give list products

`lp l = a [id_{|l|}; l]`, `l` a list of simplices of a fixed degree.

The list product of a singleton is its entry (`lp_singleton`), and list products commute with
simplicial operators (`lp_map`). The binary product is `mul a b = lp [a, b]`; it is a simplicial map
`muHom : U C × U C → U C` (`U C` the underlying simplicial set), and `lpHom` is the list product of
a list of simplicial maps into `U C`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.FreeE StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.PermList StableAdams.GammaSpaceHomotopyTheory.PtSSet

/-! ### Identity-operation representatives -/

section Reps

variable {S : Pointed.{0}} {k : SimplexCategoryᵒᵖ}

/-- The representative `[id_{|l|}; l]` of a list. -/
def lRep (l : List S) : Rep S k := ⟨l.length, identityList l.length k, l.get⟩

/-- Identity-operation representatives with the same list of inputs are equal. -/
lemma mk_idRep_eq {r r' : ℕ} (z : Fin r → S) (z' : Fin r' → S) (h : List.ofFn z = List.ofFn z') :
    mk (S := S) (k := k) ⟨r, identityList r k, z⟩ = mk ⟨r', identityList r' k, z'⟩ := by
  have hr : r = r' := by simpa using congrArg List.length h
  subst hr
  obtain rfl := List.ofFn_injective h
  rfl

lemma mk_idRep_lRep {r : ℕ} (z : Fin r → S) :
    mk (S := S) (k := k) ⟨r, identityList r k, z⟩ = mk (lRep (List.ofFn z)) :=
  mk_idRep_eq _ _ (List.ofFn_get _).symm

end Reps

/-! ### List products in an algebra -/

variable (C : Tmonad.Algebra)

/-- The list product `lp l = a [id_{|l|}; l]` in degree `k`. -/
def lp (k : SimplexCategoryᵒᵖ) (l : List (C.A.obj k)) : C.A.obj k :=
  (C.a.app k).toFun (mk (lRep l))

variable {C}

lemma lp_eq_ofFn {k : SimplexCategoryᵒᵖ} {r : ℕ} (z : Fin r → C.A.obj k) :
    (C.a.app k).toFun (mk ⟨r, identityList r k, z⟩) = lp C k (List.ofFn z) := by
  rw [mk_idRep_lRep]; rfl

theorem lp_singleton {k : SimplexCategoryᵒᵖ} (a : C.A.obj k) : lp C k [a] = a := by
  have h := congrArg (fun φ : C.A ⟶ C.A => (φ.app k).toFun a) C.unit
  simp only [NatTrans.comp_app, Pointed.Hom.comp_toFun', Function.comp_apply,
    NatTrans.id_app] at h
  refine Eq.trans ?_ h
  change (C.a.app k).toFun (mk (lRep [a])) = (C.a.app k).toFun (mk ⟨1, identityList 1 k, fun _ => a⟩)
  congr 1
  exact mk_idRep_eq _ _ (by simp)

/-- **The list products are simplicial.** -/
theorem lp_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (xs : List (C.A.obj k)) :
    (C.A.map θ).toFun (lp C k xs) = lp C l (xs.map (C.A.map θ).toFun) := by
  have h := congrArg (fun φ => Pointed.Hom.toFun φ (ReducedFreeAlgebraMonad.FreeE.mk (lRep (k := k) xs)))
    (C.a.naturality θ)
  refine h.symm.trans ?_
  change (C.a.app l).toFun (mk ⟨xs.length, identityList xs.length l,
    (C.A.map θ).toFun ∘ xs.get⟩) = _
  rw [lp_eq_ofFn]
  congr 1
  rw [← List.map_ofFn, List.ofFn_get]

/-! ### The binary product -/

/-- **The strict multiplication** `mul a b = a [id₂; a, b]` of the identity vertex of `E(2)`. -/
def mul {k : SimplexCategoryᵒᵖ} (a b : C.A.obj k) : C.A.obj k := lp C k [a, b]

/-! ### Simplicial maps -/

variable (C) in
/-- The underlying simplicial set of an algebra. -/
abbrev U : SSet.{0} := toSSet.obj C.A

/-- The list product of a list of simplicial maps into `U C`. -/
def lpHom {W : SSet.{0}} (gs : List (W ⟶ U C)) : W ⟶ U C where
  app k := TypeCat.ofHom fun w => lp C k (gs.map fun g => g.app k w)
  naturality k l θ := by
    ext w
    change lp C l (gs.map fun g => g.app l (W.map θ w)) =
      (C.A.map θ).toFun (lp C k (gs.map fun g => g.app k w))
    refine Eq.trans ?_ (lp_map (C := C) θ _).symm
    congr 1
    erw [List.map_map]
    refine List.map_congr_left fun g _ => ?_
    exact congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : _ → _)) (g.naturality θ)) w

lemma lpHom_app {W : SSet.{0}} (gs : List (W ⟶ U C)) (k : SimplexCategoryᵒᵖ) (w : W.obj k) :
    (lpHom gs).app k w = lp C k (gs.map fun g => g.app k w) := rfl

variable (C) in
/-- **The strict multiplication as a simplicial map** `U C × U C → U C`. -/
def muHom : U C ⊗ U C ⟶ U C :=
  lpHom [CartesianMonoidalCategory.fst (U C) (U C), CartesianMonoidalCategory.snd (U C) (U C)]

end StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification
