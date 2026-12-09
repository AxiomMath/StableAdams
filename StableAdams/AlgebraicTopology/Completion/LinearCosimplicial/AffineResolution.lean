module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.Kernel
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.Product.DoubleResolution
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The affine resolution of a pointed simplicial set as a pointed linear object

For a commutative ring `R` and a pointed simplicial set `(X, x₀)`:

* `E_zero`: the zero of the linear coordinates of `A^{n+1} X` is the iterated basepoint;
* **`resPt X x₀`**: the resolution `C^n = A_R^{n+1} X` with its linear structure, as a `PtLin R`;
* **`resHom φ hφ`**: a pointed map `φ : (X, x₀) ⟶ (Y, y₀)` induces a linear map of resolutions
  (`T^{n+1} φ`, in linear coordinates `mapDomain (T^n φ)`: `resHom_fL`), compatible with identities
  and composition on the linear coordinates (`resHom_id_fL`, `resHom_comp_fL`).
-/

open CategoryTheory Limits Opposite Simplicial Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.AffineProducts
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

variable {R : Type u} [CommRing R]

lemma E_zero (X : SSet.{u}) (x₀ : X _⦋0⦌) (n : ℕ) (p : SimplexCategoryᵒᵖ) :
    (linearStructure R X x₀).E n p 0 = bp R X x₀ (n + 1) p := by
  apply Subtype.ext
  change (0 : (pw (simplicialMonad R) n X).obj p →₀ R) + single (bp R X x₀ n p) 1 =
    (bp R X x₀ (n + 1) p).1
  rw [zero_add, bp_succ]
  rfl

/-- **The pointed linear resolution.** -/
abbrev resPt (X : SSet.{u}) (x₀ : X _⦋0⦌) : PtLin R where
  Z := resolution (simplicialMonad R) X
  L := linearStructure R X x₀
  zero_map α p := by
    rw [E_zero, E_zero]
    change (wordMap (simplicialMonad R) X _ _ _ _).app p _ = _
    exact wordMap_bp R X x₀ _ _ _

/-- **The resolution of a pointed map**, as a linear map. -/
def resHom {X Y : SSet.{u}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (φ : X ⟶ Y) (hφ : φ.app _ x₀ = y₀) :
    PtLin.Hom (resPt (R := R) X x₀) (resPt (R := R) Y y₀) where
  φ := resolutionMap (simplicialMonad R) φ
  h := { f := fun n => KMap (R := R) (pwMap (simplicialMonad R) n φ)
         comm := fun n => KMap_eK R (pwMap (simplicialMonad R) n φ) _
           (fun θ => bp_map R X x₀ n θ) _ (fun θ => bp_map R Y y₀ n θ)
           (fun p => pwMap_bp R φ x₀ y₀ hφ n p) }

lemma resHom_fL {X Y : SSet.{u}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (φ : X ⟶ Y) (hφ : φ.app _ x₀ = y₀)
    (n : ℕ) (p : SimplexCategoryᵒᵖ) (v : ((resPt (R := R) X x₀).L.M n).obj p) :
    ((resHom (R := R) φ hφ).h.fL n p v).1 = mapDomain ((pwMap (simplicialMonad R) n φ).app p) v.1 := by
  change (lmapDomain R R ((pwMap (simplicialMonad R) n φ).app p)) v.1 = _
  rfl

lemma resHom_comp_fL {X Y W : SSet.{u}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {w₀ : W _⦋0⦌} (φ : X ⟶ Y)
    (hφ : φ.app _ x₀ = y₀) (ψ : Y ⟶ W) (hψ : ψ.app _ y₀ = w₀) (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (v : ((resPt (R := R) X x₀).L.M n).obj p) :
    (resHom (R := R) ψ hψ).h.fL n p ((resHom (R := R) φ hφ).h.fL n p v) =
      (resHom (R := R) (φ ≫ ψ) (by change ψ.app _ (φ.app _ x₀) = w₀; rw [hφ, hψ])).h.fL n p v := by
  apply Subtype.ext
  rw [resHom_fL, resHom_fL, resHom_fL, ← mapDomain_comp, pwMap_comp]
  rfl

lemma resHom_id_fL {X : SSet.{u}} {x₀ : X _⦋0⦌} (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (v : ((resPt (R := R) X x₀).L.M n).obj p) :
    (resHom (R := R) (𝟙 X) rfl).h.fL n p v = v := by
  apply Subtype.ext
  rw [resHom_fL, pwMap_id]
  exact mapDomain_id

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
