module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Mapping cones of systems of double complexes

For a map `g : Y ⟶ X` of systems of double complexes (`Staircase`), the vertical mapping cone is
`C p 0 = Y p 0` and `C p (q + 1) = Y p (q + 1) × X p q`, with
`dh (y, x) = (dh y, -dh x)` and `dv (y, x) = (dv y, (-1)^p g y - dv x)`.
Its total complex is the mapping cone of the total map `Tot Y ⟶ Tot X`.

* `coneDh_coneDh`, `coneDv_coneDv`, `coneComm`, and the restriction laws: the cone is again a system
  of double complexes;
* `ColSurj0`, `ColSurjS`, `ColInj0`, `ColInjS`: germ surjectivity and germ injectivity of the
  column maps on cohomology, in degree `0` and in positive degree.
-/

noncomputable section

universe v

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace Diag

namespace Staircase

variable {J : Type*} [Category J] {X Y : J → ℕ → ℕ → Type v} [∀ j p q, AddCommGroup (X j p q)]
  [∀ j p q, AddCommGroup (Y j p q)]
  (dhX : ∀ j p q, X j p q →+ X j (p + 1) q) (dvX : ∀ j p q, X j p q →+ X j p (q + 1))
  (dhY : ∀ j p q, Y j p q →+ Y j (p + 1) q) (dvY : ∀ j p q, Y j p q →+ Y j p (q + 1))
  (resX : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), X j p q →+ X j' p q)
  (resY : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), Y j p q →+ Y j' p q)
  (g : ∀ j p q, Y j p q →+ X j p q)

variable (X Y) in
/-- **The cone.** -/
@[reducible] def Cone (j : J) (p : ℕ) : ℕ → Type v
  | 0 => Y j p 0
  | q + 1 => Y j p (q + 1) × X j p q

instance instCone (j : J) (p : ℕ) : ∀ q, AddCommGroup (Cone X Y j p q)
  | 0 => inferInstanceAs (AddCommGroup (Y j p 0))
  | q + 1 => inferInstanceAs (AddCommGroup (Y j p (q + 1) × X j p q))

/-- The horizontal differential of the cone. -/
def coneDh (j : J) (p : ℕ) : ∀ q, Cone X Y j p q →+ Cone X Y j (p + 1) q
  | 0 => dhY j p 0
  | q + 1 => AddMonoidHom.prodMap (dhY j p (q + 1)) (-dhX j p q)

/-- The vertical differential of the cone. -/
def coneDv (j : J) (p : ℕ) : ∀ q, Cone X Y j p q →+ Cone X Y j p (q + 1)
  | 0 => AddMonoidHom.prod (dvY j p 0) (((-1 : ℤ) ^ p) • g j p 0)
  | q + 1 => AddMonoidHom.prod ((dvY j p (q + 1)).comp (AddMonoidHom.fst _ _))
      (((-1 : ℤ) ^ p) • (g j p (q + 1)).comp (AddMonoidHom.fst _ _) -
        (dvX j p q).comp (AddMonoidHom.snd _ _))

/-- The restriction of the cone. -/
def coneRes {j j' : J} (f : j' ⟶ j) (p : ℕ) : ∀ q, Cone X Y j p q →+ Cone X Y j' p q
  | 0 => resY f p 0
  | q + 1 => AddMonoidHom.prodMap (resY f p (q + 1)) (resX f p q)

variable {dhX dvX dhY dvY resX resY g}

attribute [local simp] AddMonoidHom.prod_apply AddMonoidHom.coe_prodMap Prod.map_apply
  AddMonoidHom.comp_apply AddMonoidHom.coe_fst AddMonoidHom.coe_snd

section laws

variable (hdhX : ∀ j p q (x : X j p q), dhX j (p + 1) q (dhX j p q x) = 0)
  (hdvX : ∀ j p q (x : X j p q), dvX j p (q + 1) (dvX j p q x) = 0)
  (hcommX : ∀ j p q (x : X j p q), dhX j p (q + 1) (dvX j p q x) = dvX j (p + 1) q (dhX j p q x))
  (hdhY : ∀ j p q (y : Y j p q), dhY j (p + 1) q (dhY j p q y) = 0)
  (hdvY : ∀ j p q (y : Y j p q), dvY j p (q + 1) (dvY j p q y) = 0)
  (hcommY : ∀ j p q (y : Y j p q), dhY j p (q + 1) (dvY j p q y) = dvY j (p + 1) q (dhY j p q y))
  (hg_dh : ∀ j p q (y : Y j p q), g j (p + 1) q (dhY j p q y) = dhX j p q (g j p q y))
  (hg_dv : ∀ j p q (y : Y j p q), g j p (q + 1) (dvY j p q y) = dvX j p q (g j p q y))

include hdhX hdhY in
lemma coneDh_coneDh (j : J) (p q : ℕ) (z : Cone X Y j p q) :
    coneDh dhX dhY j (p + 1) q (coneDh dhX dhY j p q z) = 0 := by
  rcases q with _ | q
  · exact hdhY j p 0 z
  · obtain ⟨y, x⟩ := z
    refine Prod.ext (hdhY j p (q + 1) y) ?_
    show -(dhX j (p + 1) q (-(dhX j p q x))) = 0
    rw [map_neg, neg_neg, hdhX]

include hdvX hdvY hg_dv in
lemma coneDv_coneDv (j : J) (p q : ℕ) (z : Cone X Y j p q) :
    coneDv dvX dvY g j p (q + 1) (coneDv dvX dvY g j p q z) = 0 := by
  rcases q with _ | q
  · refine Prod.ext (hdvY j p 0 z) ?_
    have key : ∀ y : Y j p 0,
        ((-1 : ℤ) ^ p) • g j p 1 (dvY j p 0 y) - dvX j p 0 (((-1 : ℤ) ^ p) • g j p 0 y) = 0 :=
      fun y => by rw [hg_dv, map_zsmul, sub_self]
    exact key z
  · obtain ⟨y, x⟩ := z
    refine Prod.ext (hdvY j p (q + 1) y) ?_
    show ((-1 : ℤ) ^ p) • g j p (q + 2) (dvY j p (q + 1) y) -
      dvX j p (q + 1) (((-1 : ℤ) ^ p) • g j p (q + 1) y - dvX j p q x) = 0
    rw [hg_dv, map_sub, map_zsmul, hdvX, sub_zero, sub_self]

include hcommX hcommY hg_dh in
lemma coneComm (j : J) (p q : ℕ) (z : Cone X Y j p q) :
    coneDh dhX dhY j p (q + 1) (coneDv dvX dvY g j p q z) =
      coneDv dvX dvY g j (p + 1) q (coneDh dhX dhY j p q z) := by
  rcases q with _ | q
  · refine Prod.ext (hcommY j p 0 z) ?_
    have key : ∀ y : Y j p 0, -(dhX j p 0 (((-1 : ℤ) ^ p) • g j p 0 y)) =
        ((-1 : ℤ) ^ (p + 1)) • g j (p + 1) 0 (dhY j p 0 y) :=
      fun y => by rw [hg_dh, map_zsmul, pow_succ, mul_neg_one, neg_smul]
    exact key z
  · obtain ⟨y, x⟩ := z
    refine Prod.ext (hcommY j p (q + 1) y) ?_
    show -(dhX j p (q + 1) (((-1 : ℤ) ^ p) • g j p (q + 1) y - dvX j p q x)) =
      ((-1 : ℤ) ^ (p + 1)) • g j (p + 1) (q + 1) (dhY j p (q + 1) y) - dvX j (p + 1) q (-(dhX j p q x))
    rw [hg_dh, map_sub, map_zsmul, hcommX, map_neg, pow_succ, mul_neg_one, neg_smul]
    abel

end laws

section res

variable (hresX_dh : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    resX f (p + 1) q (dhX j p q x) = dhX j' p q (resX f p q x))
  (hresX_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    resX f p (q + 1) (dvX j p q x) = dvX j' p q (resX f p q x))
  (hresX_comp : ∀ {j j' j'' : J} (g' : j'' ⟶ j') (f : j' ⟶ j) p q (x : X j p q),
    resX (g' ≫ f) p q x = resX g' p q (resX f p q x))
  (hresY_dh : ∀ {j j' : J} (f : j' ⟶ j) p q (y : Y j p q),
    resY f (p + 1) q (dhY j p q y) = dhY j' p q (resY f p q y))
  (hresY_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (y : Y j p q),
    resY f p (q + 1) (dvY j p q y) = dvY j' p q (resY f p q y))
  (hresY_comp : ∀ {j j' j'' : J} (g' : j'' ⟶ j') (f : j' ⟶ j) p q (y : Y j p q),
    resY (g' ≫ f) p q y = resY g' p q (resY f p q y))
  (hg_res : ∀ {j j' : J} (f : j' ⟶ j) p q (y : Y j p q),
    resX f p q (g j p q y) = g j' p q (resY f p q y))

include hresX_dh hresY_dh in
lemma coneRes_dh {j j' : J} (f : j' ⟶ j) (p q : ℕ) (z : Cone X Y j p q) :
    coneRes resX resY f (p + 1) q (coneDh dhX dhY j p q z) =
      coneDh dhX dhY j' p q (coneRes resX resY f p q z) := by
  rcases q with _ | q
  · exact hresY_dh f p 0 z
  · obtain ⟨y, x⟩ := z
    refine Prod.ext (hresY_dh f p (q + 1) y) ?_
    show resX f (p + 1) q (-(dhX j p q x)) = -(dhX j' p q (resX f p q x))
    rw [map_neg, hresX_dh]

include hresX_dv hresY_dv hg_res in
lemma coneRes_dv {j j' : J} (f : j' ⟶ j) (p q : ℕ) (z : Cone X Y j p q) :
    coneRes resX resY f p (q + 1) (coneDv dvX dvY g j p q z) =
      coneDv dvX dvY g j' p q (coneRes resX resY f p q z) := by
  rcases q with _ | q
  · refine Prod.ext (hresY_dv f p 0 z) ?_
    have key : ∀ y : Y j p 0,
        resX f p 0 (((-1 : ℤ) ^ p) • g j p 0 y) = ((-1 : ℤ) ^ p) • g j' p 0 (resY f p 0 y) :=
      fun y => by rw [map_zsmul, hg_res]
    exact key z
  · obtain ⟨y, x⟩ := z
    refine Prod.ext (hresY_dv f p (q + 1) y) ?_
    show resX f p (q + 1) (((-1 : ℤ) ^ p) • g j p (q + 1) y - dvX j p q x) =
      ((-1 : ℤ) ^ p) • g j' p (q + 1) (resY f p (q + 1) y) - dvX j' p q (resX f p q x)
    rw [map_sub, map_zsmul, hg_res, hresX_dv]

include hresX_comp hresY_comp in
lemma coneRes_comp {j j' j'' : J} (g' : j'' ⟶ j') (f : j' ⟶ j) (p q : ℕ) (z : Cone X Y j p q) :
    coneRes resX resY (g' ≫ f) p q z = coneRes resX resY g' p q (coneRes resX resY f p q z) := by
  rcases q with _ | q
  · exact hresY_comp g' f p 0 z
  · obtain ⟨y, x⟩ := z
    exact Prod.ext (hresY_comp g' f p (q + 1) y) (hresX_comp g' f p q x)

/-! ### Germ cohomology isomorphisms of columns -/

variable (dvX dvY resX resY g)

/-- Germ surjectivity of the column maps in degree `0`. -/
def ColSurj0 : Prop := ∀ (j : J) (p : ℕ) (x : X j p 0), dvX j p 0 x = 0 →
  ∃ (j' : J) (f : j' ⟶ j) (y : Y j' p 0), dvY j' p 0 y = 0 ∧ resX f p 0 x = g j' p 0 y

/-- Germ surjectivity of the column maps in positive degree. -/
def ColSurjS : Prop := ∀ (j : J) (p q : ℕ) (x : X j p (q + 1)), dvX j p (q + 1) x = 0 →
  ∃ (j' : J) (f : j' ⟶ j) (y : Y j' p (q + 1)) (w : X j' p q), dvY j' p (q + 1) y = 0 ∧
    resX f p (q + 1) x = g j' p (q + 1) y + dvX j' p q w

/-- Germ injectivity of the column maps in degree `0`. -/
def ColInj0 : Prop := ∀ (j : J) (p : ℕ) (y : Y j p 0), dvY j p 0 y = 0 → g j p 0 y = 0 →
  ∃ (j' : J) (f : j' ⟶ j), resY f p 0 y = 0

/-- Germ injectivity of the column maps in positive degree. -/
def ColInjS : Prop := ∀ (j : J) (p q : ℕ) (y : Y j p (q + 1)) (x : X j p q),
  dvY j p (q + 1) y = 0 → g j p (q + 1) y = dvX j p q x →
    ∃ (j' : J) (f : j' ⟶ j) (y' : Y j' p q), resY f p (q + 1) y = dvY j' p q y'

variable {dvX dvY resX resY g}

lemma sgn_sq (p : ℕ) : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ p) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

end res

end Staircase

end Diag

end StableAdams.EtaleHomotopyType
