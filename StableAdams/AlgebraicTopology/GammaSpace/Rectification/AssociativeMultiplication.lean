module

public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.Basic
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict associative multiplication of a reduced Barratt–Eccles algebra

For a `T`-algebra `C` (`T = UniverseGeneralFreeAlgebraMonad.FreeEU.Tmonad`, the reduced free Barratt–Eccles algebra monad
on pointed simplicial sets), the *identity* operations `id_r ∈ E(r)` (identity permutation in
every coordinate, `RelativeCategoryHammocks.identityList`) give list products

`lp l = a [id_{|l|}; l]`, `l` a list of simplices of a fixed degree,

and these satisfy the **generalized associativity** `lp (map lp ls) = lp (flatten ls)`
(`lp_flatten`), from the algebra axiom `a ∘ T a = a ∘ μ` and the operad identity
`γ(id_k; id_{n_1}, …, id_{n_k}) = id_{Σ n_a}` (`RelativeCategoryHammocks.identityList_comp`). In particular the binary
product `mul a b = lp [a, b]` is strictly associative and strictly unital with unit the basepoint
`* = a [id_0;] = lp []` (`mul_assoc'`, `one_mul'`, `mul_one'`), and it is a simplicial map
`muHom : U C × U C → U C` (`U C` the underlying simplicial set).

Nothing here is commutative: the identity operations are not a symmetric suboperad.

Universe-general: the label universe is an arbitrary `u`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.PermList StableAdams.GammaSpaceHomotopyTheory.PtSSet

/-! ### Identity-operation representatives -/

section Reps

variable {S : Pointed.{u}} {k : SimplexCategoryᵒᵖ}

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

lemma finRange_flatMap_get {α : Type*} (l : List (List α)) :
    (List.finRange l.length).flatMap (fun a => l.get a) = l.flatten := by
  rw [List.flatMap]
  show (List.map l.get _).flatten = _
  rw [← List.ofFn_eq_map, List.ofFn_get]

/-- **Substitution of identity operations concatenates the inputs.** -/
lemma muSet_lRep (ls : List (List S)) :
    muSet (S := S) (k := k) (mk ⟨ls.length, identityList ls.length k, fun a => mk (lRep (ls.get a))⟩) =
      mk (lRep ls.flatten) := by
  rw [muSet_mk_mk]
  unfold compRep lRep
  dsimp only
  rw [identityList_comp]
  refine mk_idRep_eq _ _ ?_
  rw [List.ofFn_get, List.ofFn_eq_map]
  have e := toList_comp_map (k := k) (identityList ls.length k)
    (fun a => (ls.get a).length) (fun a => identityList (ls.get a).length k) 0
  rw [identityList_comp] at e
  change (toList (1 : Equiv.Perm (Fin _))).map _ =
    (toList (1 : Equiv.Perm (Fin _))).flatMap fun a => (toList (1 : Equiv.Perm (Fin _))).map _ at e
  simp only [toList_one] at e
  have e2 := congrArg (List.map (fun p : Σ a : Fin ls.length, Fin (ls.get a).length =>
    (ls.get p.1).get p.2)) e
  rw [List.map_map, List.map_flatMap] at e2
  refine e2.trans ?_
  simp only [List.map_map]
  rw [← finRange_flatMap_get]
  congr 1
  funext a
  rw [← List.ofFn_eq_map]
  exact List.ofFn_get _

end Reps

/-! ### List products in an algebra -/

variable (C : Tmonad.{u}.Algebra)

/-- The list product `lp l = a [id_{|l|}; l]` in degree `k`. -/
def lp (k : SimplexCategoryᵒᵖ) (l : List (C.A.obj k)) : C.A.obj k :=
  (C.a.app k).toFun (mk (lRep l))

variable {C}

lemma lp_eq_ofFn {k : SimplexCategoryᵒᵖ} {r : ℕ} (z : Fin r → C.A.obj k) :
    (C.a.app k).toFun (mk ⟨r, identityList r k, z⟩) = lp C k (List.ofFn z) := by
  rw [mk_idRep_lRep]; rfl

/-- **Generalized associativity** of the list products. -/
theorem lp_flatten {k : SimplexCategoryᵒᵖ} (ls : List (List (C.A.obj k))) :
    lp C k (ls.map (lp C k)) = lp C k ls.flatten := by
  have h1 : lp C k (ls.map (lp C k)) = (C.a.app k).toFun (((Tmonad.map C.a).app k).toFun
      (mk ⟨ls.length, identityList ls.length k, fun a => mk (lRep (ls.get a))⟩)) := by
    change (C.a.app k).toFun (mk (lRep _)) = (C.a.app k).toFun
      (mk ⟨ls.length, identityList ls.length k, fun a => (C.a.app k).toFun (mk (lRep (ls.get a)))⟩)
    congr 1
    refine mk_idRep_eq _ _ ?_
    rw [List.ofFn_get]
    conv_lhs => rw [← List.ofFn_get ls]
    rw [List.map_ofFn]
    rfl
  rw [h1]
  have h3 : muSet (S := C.A.obj k) (k := k)
      (mk ⟨ls.length, identityList ls.length k, fun a => mk (lRep (ls.get a))⟩) =
      mk (lRep ls.flatten) := muSet_lRep ls
  have h4 := congrArg (fun φ : Tmonad.obj (Tmonad.obj C.A) ⟶ C.A => (φ.app k).toFun
    (mk (S := TPt (C.A.obj k) k) (k := k)
      ⟨ls.length, identityList ls.length k, fun a => mk (lRep (ls.get a))⟩)) C.assoc
  refine h4.symm.trans ?_
  exact congrArg (C.a.app k).toFun h3

theorem lp_singleton {k : SimplexCategoryᵒᵖ} (a : C.A.obj k) : lp C k [a] = a := by
  have h := congrArg (fun φ : C.A ⟶ C.A => (φ.app k).toFun a) C.unit
  simp only [NatTrans.comp_app, Pointed.Hom.comp_toFun', Function.comp_apply,
    NatTrans.id_app] at h
  refine Eq.trans ?_ h
  change (C.a.app k).toFun (mk (lRep [a])) = (C.a.app k).toFun (mk ⟨1, identityList 1 k, fun _ => a⟩)
  congr 1
  exact mk_idRep_eq _ _ (by simp)

theorem lp_nil (k : SimplexCategoryᵒᵖ) : lp C k [] = (C.A.obj k).point := by
  refine Eq.trans ?_ (C.a.app k).map_point
  change (C.a.app k).toFun (mk (lRep [])) = (C.a.app k).toFun (mk ⟨0, identityList 0 k, Fin.elim0⟩)
  congr 1
  exact mk_idRep_eq _ _ (by simp)

/-- **The list products are simplicial.** -/
theorem lp_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (xs : List (C.A.obj k)) :
    (C.A.map θ).toFun (lp C k xs) = lp C l (xs.map (C.A.map θ).toFun) := by
  have h := congrArg (fun φ => Pointed.Hom.toFun φ (UniverseGeneralFreeAlgebraMonad.FreeEU.mk (lRep (k := k) xs)))
    (C.a.naturality θ)
  refine h.symm.trans ?_
  change (C.a.app l).toFun (mk ⟨xs.length, identityList xs.length l,
    (C.A.map θ).toFun ∘ xs.get⟩) = _
  rw [lp_eq_ofFn]
  congr 1
  rw [← List.map_ofFn, List.ofFn_get]

/-- **Algebra maps preserve the list products.** -/
theorem lp_hom {C' : Tmonad.{u}.Algebra} (g : C ⟶ C') {k : SimplexCategoryᵒᵖ}
    (xs : List (C.A.obj k)) :
    (g.f.app k).toFun (lp C k xs) = lp C' k (xs.map (g.f.app k).toFun) := by
  have h := congrArg (fun φ : Tmonad.obj C.A ⟶ C'.A => (φ.app k).toFun
    (UniverseGeneralFreeAlgebraMonad.FreeEU.mk (lRep (k := k) xs))) g.h
  refine h.symm.trans ?_
  change (C'.a.app k).toFun (mk ⟨xs.length, identityList xs.length k,
    (g.f.app k).toFun ∘ xs.get⟩) = _
  rw [lp_eq_ofFn]
  congr 1
  rw [← List.map_ofFn, List.ofFn_get]

/-! ### The binary product -/

/-- **The strict multiplication** `mul a b = a [id₂; a, b]` of the identity vertex of `E(2)`. -/
def mul {k : SimplexCategoryᵒᵖ} (a b : C.A.obj k) : C.A.obj k := lp C k [a, b]

lemma lp_cons {k : SimplexCategoryᵒᵖ} (a : C.A.obj k) (xs : List (C.A.obj k)) :
    lp C k (a :: xs) = mul a (lp C k xs) := by
  unfold mul
  have := lp_flatten (C := C) [[a], xs]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    lp_singleton] at this
  rw [this]; rfl

/-- **Strict associativity.** -/
theorem mul_assoc' {k : SimplexCategoryᵒᵖ} (a b c : C.A.obj k) :
    mul (mul a b) c = mul a (mul b c) := by
  have h1 := lp_flatten (C := C) [[a, b], [c]]
  have h2 := lp_flatten (C := C) [[a], [b, c]]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    lp_singleton, List.cons_append, List.nil_append] at h1 h2
  unfold mul
  rw [h1, h2]

/-- **The basepoint is a strict left unit.** -/
theorem one_mul' {k : SimplexCategoryᵒᵖ} (b : C.A.obj k) : mul (C.A.obj k).point b = b := by
  have h := lp_flatten (C := C) [[], [b]]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    lp_singleton, List.nil_append, lp_nil] at h
  exact h

/-- **The basepoint is a strict right unit.** -/
theorem mul_one' {k : SimplexCategoryᵒᵖ} (a : C.A.obj k) : mul a (C.A.obj k).point = a := by
  have h := lp_flatten (C := C) [[a], []]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    lp_singleton, lp_nil] at h
  exact h

lemma mul_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (a b : C.A.obj k) :
    (C.A.map θ).toFun (mul a b) = mul ((C.A.map θ).toFun a) ((C.A.map θ).toFun b) := by
  unfold mul; rw [lp_map]; rfl

lemma mul_hom {C' : Tmonad.{u}.Algebra} (g : C ⟶ C') {k : SimplexCategoryᵒᵖ} (a b : C.A.obj k) :
    (g.f.app k).toFun (mul a b) = mul ((g.f.app k).toFun a) ((g.f.app k).toFun b) := by
  unfold mul; rw [lp_hom]; rfl

/-! ### Simplicial maps -/

variable (C) in
/-- The underlying simplicial set of an algebra. -/
abbrev U : SSet.{u} := toSSet.obj C.A

/-- The list product of a list of simplicial maps into `U C`. -/
def lpHom {W : SSet.{u}} (gs : List (W ⟶ U C)) : W ⟶ U C where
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

lemma lpHom_app {W : SSet.{u}} (gs : List (W ⟶ U C)) (k : SimplexCategoryᵒᵖ) (w : W.obj k) :
    (lpHom gs).app k w = lp C k (gs.map fun g => g.app k w) := rfl

variable (C) in
/-- **The strict multiplication as a simplicial map** `U C × U C → U C`. -/
def muHom : U C ⊗ U C ⟶ U C :=
  lpHom [CartesianMonoidalCategory.fst (U C) (U C), CartesianMonoidalCategory.snd (U C) (U C)]

variable (C) in
/-- The unit `W → U C` at the basepoint. -/
def oneHom (W : SSet.{u}) : W ⟶ U C := lpHom []

lemma lpHom_comp {V W : SSet.{u}} (f : V ⟶ W) (gs : List (W ⟶ U C)) :
    f ≫ lpHom gs = lpHom (gs.map (f ≫ ·)) := by
  ext k v
  change lp C k _ = lp C k _
  erw [List.map_map]
  rfl

lemma lpHom_flatten {W : SSet.{u}} (gss : List (List (W ⟶ U C))) :
    lpHom (gss.map lpHom) = lpHom gss.flatten := by
  ext k w
  let ev : (W ⟶ U C) → C.A.obj k := fun g => g.app k w
  change lp C k ((gss.map lpHom).map ev) = lp C k (gss.flatten.map ev)
  have e1 : (gss.map lpHom).map ev = (gss.map (List.map ev)).map (lp C k) := by
    rw [List.map_map, List.map_map]; rfl
  rw [e1, lp_flatten, List.map_flatten]

lemma lpHom_singleton {W : SSet.{u}} (g : W ⟶ U C) : lpHom [g] = g := by
  ext k w
  exact lp_singleton _

lemma lift_muHom {W : SSet.{u}} (g h : W ⟶ U C) :
    CartesianMonoidalCategory.lift g h ≫ muHom C = lpHom [g, h] := by
  rw [muHom, lpHom_comp]
  simp

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification
