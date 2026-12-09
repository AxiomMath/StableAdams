module

public import StableAdams.AlgebraicTopology.Completion.Product.LinearHom
public import StableAdams.AlgebraicTopology.Completion.StableRange.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed linear cosimplicial simplicial sets and their sub-objects

A *pointed linear* cosimplicial simplicial set (`PtLin R`) is a cosimplicial simplicial set `Z`
with a linear structure `L` (`Z^n ≅ U (M n)`, linear codegeneracies and positive cofaces) whose
zero family `E 0` is preserved by every cosimplicial operator (also by `d⁰`, which need not be
linear). The resolution of a pointed simplicial set is the motivating example.

* `PtLin.op`: the cosimplicial operators in linear coordinates; `op_zero`, `op_id`, `op_comp`,
  `op_map`;
* `PtLin.SubFam`: families of simplicial submodules stable under every cosimplicial operator, and
  the sub-object `PtLin.sub` with its inclusion `PtLin.subInc` (a `LinearHom`);
* `PtLin.Hom`: linear maps of pointed linear objects; `Hom.op_fL` (they commute with all
  cosimplicial operators), `Hom.kerFam` (kernels are sub-objects).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel

/-- A map into `G` landing degreewise in `S` factors through `subObj G S`. -/
def liftSub {R : Type u} [CommRing R] {G K : SimplicialObject (ModuleCat.{u} R)}
    (S : ∀ n, Submodule R (G.obj n))
    (hS : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : G.obj m), x ∈ S m → (G.map θ).hom x ∈ S n)
    (g : K ⟶ G) (hg : ∀ n (x : K.obj n), (g.app n).hom x ∈ S n) :
    K ⟶ StableRange.subObj G S hS where
  app n := ModuleCat.ofHom ((g.app n).hom.codRestrict _ fun x => hg n x)
  naturality m n θ := by
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply (F := K ⋙ forget _) (G := G ⋙ forget _)
      (Functor.whiskerRight g (forget _)) θ x

/-- A cosimplicial simplicial set with a linear structure whose zero family is cosimplicial. -/
structure PtLin (R : Type u) [CommRing R] where
  /-- The cosimplicial simplicial set. -/
  Z : CosimplicialObject SSet.{u}
  /-- Its linear structure. -/
  L : LinearStructure R Z
  /-- Every cosimplicial operator preserves the zero family. -/
  zero_map : ∀ {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) (p : SimplexCategoryᵒᵖ),
    (Z.map α).app p (L.E m p 0) = L.E m' p 0

namespace PtLin

variable {R : Type u} [CommRing R] (A : PtLin R)

/-- The inverse of the linear coordinates. -/
def Einv (m : ℕ) (p : SimplexCategoryᵒᵖ) (y : (A.Z.obj ⦋m⦌).obj p) : (A.L.M m).obj p :=
  (A.L.e m).inv.app p y

@[simp] lemma E_Einv (m : ℕ) (p : SimplexCategoryᵒᵖ) (y : (A.Z.obj ⦋m⦌).obj p) :
    A.L.E m p (A.Einv m p y) = y :=
  congrArg (fun g => g.app p y) (A.L.e m).inv_hom_id

@[simp] lemma Einv_E (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (A.L.M m).obj p) :
    A.Einv m p (A.L.E m p x) = x :=
  congrArg (fun g => g.app p x) (A.L.e m).hom_inv_id

/-- The cosimplicial operator `α` in linear coordinates. -/
def op {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) (p : SimplexCategoryᵒᵖ) (x : (A.L.M m).obj p) :
    (A.L.M m').obj p :=
  A.Einv m' p ((A.Z.map α).app p (A.L.E m p x))

@[simp] lemma E_op {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) (p : SimplexCategoryᵒᵖ) (x : (A.L.M m).obj p) :
    A.L.E m' p (A.op α p x) = (A.Z.map α).app p (A.L.E m p x) :=
  A.E_Einv _ _ _

lemma op_zero {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) (p : SimplexCategoryᵒᵖ) : A.op α p 0 = 0 := by
  apply A.L.E_injective
  rw [E_op, A.zero_map]

lemma op_id (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (A.L.M m).obj p) : A.op (𝟙 ⦋m⦌) p x = x := by
  apply A.L.E_injective
  rw [E_op, A.Z.map_id]
  rfl

lemma op_comp {m m' m'' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) (β : ⦋m'⦌ ⟶ ⦋m''⦌) (p : SimplexCategoryᵒᵖ)
    (x : (A.L.M m).obj p) : A.op (α ≫ β) p x = A.op β p (A.op α p x) := by
  apply A.L.E_injective
  rw [E_op, E_op, E_op, A.Z.map_comp]
  rfl

lemma op_map {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p')
    (x : (A.L.M m).obj p) :
    A.op α p' (((A.L.M m).map θ).hom x) = ((A.L.M m').map θ).hom (A.op α p x) := by
  apply A.L.E_injective
  rw [E_op, LinearStructure.E_map, LinearStructure.E_map, E_op]
  exact NatTrans.naturality_apply (A.Z.map α) θ _

lemma op_σ (n i : ℕ) (hi : i < n + 1) (p : SimplexCategoryᵒᵖ) (x : (A.L.M (n + 1)).obj p) :
    A.op (SimplexCategory.σ ⟨i, hi⟩) p x = A.L.sL n i hi p x := by
  apply A.L.E_injective
  rw [E_op, LinearStructure.E_sL]
  rfl

lemma op_δ (n i : ℕ) (hi : i < n + 2) (h0 : 0 < i) (p : SimplexCategoryᵒᵖ)
    (x : (A.L.M n).obj p) :
    A.op (SimplexCategory.δ ⟨i, hi⟩) p x = A.L.dL n i hi h0 p x := by
  apply A.L.E_injective
  rw [E_op, LinearStructure.E_dL]
  rfl

/-! ### Sub-objects -/

/-- A family of simplicial submodules stable under every cosimplicial operator. -/
structure SubFam where
  /-- The submodules. -/
  S : ∀ (m : ℕ) (p : SimplexCategoryᵒᵖ), Submodule R ((A.L.M m).obj p)
  /-- Simplicial stability. -/
  simp_stable : ∀ (m : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (x : (A.L.M m).obj p),
    x ∈ S m p → ((A.L.M m).map θ).hom x ∈ S m p'
  /-- Cosimplicial stability. -/
  cos_stable : ∀ {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) (p : SimplexCategoryᵒᵖ) (x : (A.L.M m).obj p),
    x ∈ S m p → A.op α p x ∈ S m' p

variable {A} (F : A.SubFam)

/-- The simplicial submodule in cosimplicial degree `m`. -/
abbrev subMod (m : ℕ) : SimplicialObject (ModuleCat.{u} R) :=
  StableRange.subObj (A.L.M m) (fun p => F.S m p) (fun θ x hx => F.simp_stable m θ x hx)

/-- The cosimplicial operator on the sub-object, at simplicial degree `p`. -/
def subOp {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) (p : SimplexCategoryᵒᵖ) :
    (subMod F m ⋙ forget _).obj p ⟶ (subMod F m' ⋙ forget _).obj p :=
  TypeCat.ofHom fun x => ⟨A.op α p x.1, F.cos_stable α p x.1 x.2⟩

/-- The sub-object as a cosimplicial simplicial set. -/
def subZ : CosimplicialObject SSet.{u} where
  obj n := subMod F n.len ⋙ forget _
  map {n n'} α :=
    { app := fun p => subOp F (m := n.len) (m' := n'.len) α p
      naturality := fun p p' θ => by
        ext x
        apply Subtype.ext
        exact A.op_map α θ x.1 }
  map_id n := by
    ext p x
    apply Subtype.ext
    exact A.op_id n.len p x.1
  map_comp α β := by
    ext p x
    apply Subtype.ext
    exact A.op_comp α β p x.1

/-- The restricted codegeneracies. -/
def subS (n : ℕ) (i : Fin (n + 1)) : subMod F (n + 1) ⟶ subMod F n :=
  liftSub _ _ (StableRange.subι _ _ _ ≫ A.L.s n i) fun p x => by
    have := F.cos_stable (SimplexCategory.σ i) p x.1 x.2
    rw [A.op_σ n i.1 i.2] at this
    exact this

/-- The restricted positive cofaces. -/
def subD (n : ℕ) (i : Fin (n + 2)) (hi : i ≠ 0) : subMod F n ⟶ subMod F (n + 1) :=
  liftSub _ _ (StableRange.subι _ _ _ ≫ A.L.d n i hi) fun p x => by
    have := F.cos_stable (SimplexCategory.δ i) p x.1 x.2
    rw [A.op_δ n i.1 i.2 (Nat.pos_of_ne_zero fun h => hi (Fin.ext h))] at this
    exact this

/-- The linear structure of the sub-object. -/
def subL : LinearStructure R (subZ F) where
  M m := subMod F m
  e m := Iso.refl _
  s n i := subS F n i
  s_comm n i := by
    ext p x
    apply Subtype.ext
    exact (A.op_σ n i.1 i.2 p x.1).symm
  d n i hi := subD F n i hi
  d_comm n i hi := by
    ext p x
    apply Subtype.ext
    exact (A.op_δ n i.1 i.2 (Nat.pos_of_ne_zero fun h => hi (Fin.ext h)) p x.1).symm

/-- **The sub-object**, a pointed linear cosimplicial simplicial set. -/
def sub : PtLin R where
  Z := subZ F
  L := subL F
  zero_map α p := by
    apply Subtype.ext
    exact A.op_zero α p

/-- The inclusion of the sub-object. -/
def subInc : (sub F).Z ⟶ A.Z where
  app n := Functor.whiskerRight (StableRange.subι _ _ _) (forget _) ≫ (A.L.e n.len).hom
  naturality n n' α := by
    ext p x
    change A.L.E n'.len p (A.op α p x.1) = (A.Z.map α).app p (A.L.E n.len p x.1)
    exact A.E_op α p x.1

/-- The inclusion is linear. -/
def subIncHom : LinearHom (sub F).L A.L (subInc F) where
  f _ := StableRange.subι _ _ _
  comm _ := rfl

lemma subInc_injective (m : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Injective (((subInc F).app ⦋m⦌).app p) := by
  intro x y h
  exact Subtype.ext (A.L.E_injective m p h)

end PtLin

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
