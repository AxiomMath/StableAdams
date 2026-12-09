module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonad
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced free module on a pointed set

For a pointed set `(X, x₀)`, `L(X) = R[X]/R[x₀]`. It is left adjoint to the underlying
pointed-set functor `U` (basepoint `0`), and the monad `U L` is isomorphic to the pointed lift
of the affine monad `A_R`, via `φ(a) = [a]`, `φ⁻¹([v]) = v + (1 - ε v)[x₀]`.
-/

open CategoryTheory Finsupp

universe u v w

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ReducedFree

open StableAdams.ArithmeticFractureSquare.Affine

variable (R : Type u) [CommRing R]

/-! ### The reduced free module -/

/-- The line `R[x₀]` spanned by the basepoint. -/
abbrev basept (X : Pointed.{u}) : Submodule R (X →₀ R) := R ∙ single X.point 1

/-- `L(X) = R[X]/R[x₀]`. -/
abbrev Lmod (X : Pointed.{u}) : Type u := (X →₀ R) ⧸ basept R X

variable {R}

/-- `e_x`, the class of `[x]`. -/
def e {X : Pointed.{u}} (x : X) : Lmod R X := Submodule.Quotient.mk (single x 1)

theorem e_point (X : Pointed.{u}) : e (R := R) X.point = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)

theorem basept_le_comap {X Y : Pointed.{u}} (f : X ⟶ Y) :
    basept R X ≤ (basept R Y).comap (lmapDomain R R f.toFun) := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, lmapDomain_apply,
    mapDomain_single, f.map_point]
  exact Submodule.mem_span_singleton_self _

/-- Pushforward descends to `L`. -/
def Lmap {X Y : Pointed.{u}} (f : X ⟶ Y) : Lmod R X →ₗ[R] Lmod R Y :=
  Submodule.mapQ _ _ (lmapDomain R R f.toFun) (basept_le_comap f)

theorem Lmap_mk {X Y : Pointed.{u}} (f : X ⟶ Y) (v : X →₀ R) :
    Lmap f (Submodule.Quotient.mk v) = Submodule.Quotient.mk (mapDomain f.toFun v) := rfl

theorem Lmap_e {X Y : Pointed.{u}} (f : X ⟶ Y) (x : X) : Lmap (R := R) f (e x) = e (f.toFun x) := by
  rw [e, Lmap_mk, mapDomain_single]; rfl

variable (R)

/-- `L : Pointed ⥤ ModuleCat R`. -/
def L : Pointed.{u} ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R (Lmod R X)
  map f := ModuleCat.ofHom (Lmap f)
  map_id X := by
    ext x
    change Lmap (𝟙 X) (e x) = e x
    exact Lmap_e _ x
  map_comp f g := by
    ext x
    change Lmap (f ≫ g) (e x) = Lmap g (Lmap f (e x))
    rw [Lmap_e, Lmap_e, Lmap_e]; rfl

/-- `U : ModuleCat R ⥤ Pointed`, the underlying set pointed by `0`. -/
abbrev U : ModuleCat.{u} R ⥤ Pointed.{u} where
  obj M := ⟨M, 0⟩
  map f := ⟨f.hom, map_zero _⟩

variable {R}

/-- The descent of `Σ cₓ [x] ↦ Σ cₓ g(x)` for a pointed map `g : X → M`. -/
def lift {X : Pointed.{u}} {M : ModuleCat.{u} R} (g : X ⟶ (U R).obj M) : Lmod R X →ₗ[R] M :=
  Submodule.liftQ _ (linearCombination R (fun x => (g.toFun x : M))) <| by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, linearCombination_single,
      one_smul]
    exact g.map_point

theorem lift_mk {X : Pointed.{u}} {M : ModuleCat.{u} R} (g : X ⟶ (U R).obj M) (v : X →₀ R) :
    lift g (Submodule.Quotient.mk v) = linearCombination R (fun x => (g.toFun x : M)) v := rfl

theorem lift_e {X : Pointed.{u}} {M : ModuleCat.{u} R} (g : X ⟶ (U R).obj M) (x : X) :
    lift g (e x) = (g.toFun x : M) := by
  rw [e, lift_mk, linearCombination_single, one_smul]

variable (R)

variable {R}

/-- The basepoint of `U M` is `0`. -/
theorem U_point (M : ModuleCat.{u} R) : (((U R).obj M).point : M) = 0 := rfl

/-! ### The pointed lift of the affine monad -/

variable (R)

/-- `A_R X`, pointed by `[x₀]`. -/
abbrev Aobj (X : Pointed.{u}) : Pointed.{u} := ⟨A R X.X, unit X.point⟩

/-! ### The comparison `φ` -/

variable {R}

/-- The augmentation as a linear map. -/
def augL (X : Type u) : (X →₀ R) →ₗ[R] R where
  toFun := aug R
  map_add' := aug_add R
  map_smul' := aug_smul R

theorem augL_apply {X : Type u} (v : X →₀ R) : augL X v = aug R v := rfl

/-! ### Factorization through the augmentation kernel -/

/-- The augmentation kernel `K = ker ε`. -/
abbrev K (X : Type u) : Submodule R (X →₀ R) := LinearMap.ker (augL (R := R) X)

/-- Translation `a ↦ a - [x₀]`, `A_R X ≃ K`. -/
def translate (X : Pointed.{u}) : A R X.X ≃ K (R := R) X.X where
  toFun a := ⟨a.1 - single X.point 1, by
    rw [LinearMap.mem_ker, augL_apply, sub_eq_add_neg, aug_add, ← neg_one_smul R, aug_smul,
      aug_single, a.2]
    ring⟩
  invFun k := ⟨k.1 + single X.point 1, by
    rw [aug_add, ← augL_apply, LinearMap.mem_ker.1 k.2, aug_single, zero_add]⟩
  left_inv a := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (add_sub_cancel_right _ _)

/-! ### The monad isomorphism -/

variable (R)

variable {R}

/-! ### Transport of resolutions along monad morphisms

Generic (any category); provenance: written for this record, reusable by other sections. -/

/-! ### Resolutions and the degreewise statements -/


variable (R)

end StableAdams.ArithmeticFractureSquare.ReducedFree

end
