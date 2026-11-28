module

public import StableAdams.AlgebraicTopology.Completion.StableRange.CrossTermPresentation
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
public import StableAdams.CategoryTheory.Monad.SplitResolutionOfAlgebra
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unnormalized chains of `U G`, `U G × U G`, `U G × U G × U G` and the cross term

For a simplicial module `G` over a commutative ring `R`:

* `dA X n` is the differential `R[X_{n+1}] → R[X_n]` of the alternating face map complex of the
  free simplicial module `R[X] = AffineFree.F R X` (`dA_apply`: `Σ (-1)^i [δ_i]`), natural in maps
  of simplicial sets (`dA_natural`);
* `zM G : U G ⟶ U G` is the zero map, `X2 G = U G ⊗ U G`, `X3 G = U G ⊗ U G ⊗ U G`;
* `crossT G n ⊆ R[(X2 G)_n]` is the cross term: the joint kernel of the pushforwards along
  `zM ⊗ 𝟙` and `𝟙 ⊗ zM` (`(x, y) ↦ (0, y)`, `(x, y) ↦ (x, 0)`), i.e. degreewise
  `crossSub R (G_n)`; it is closed under `dA`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree

variable {R : Type u} [CommRing R]

/-! ### The alternating differential on free chains -/

section Chains

variable (R) in
/-- The differential `R[X_{n+1}] → R[X_n]`, `Σ (-1)^i [δ_i]`. -/
def dA (X : SSet.{u}) (n : ℕ) : (X _⦋n + 1⦌ →₀ R) →ₗ[R] (X _⦋n⦌ →₀ R) :=
  ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) • lmapDomain R R (X.δ i)

lemma dA_apply (X : SSet.{u}) (n : ℕ) (w : X _⦋n + 1⦌ →₀ R) :
    dA R X n w = ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) • mapDomain (X.δ i) w := by
  rw [dA, LinearMap.sum_apply]
  rfl

/-- `dA` is the differential of the alternating face map complex of `R[X]`. -/
lemma d_eq_dA (X : SSet.{u}) (n : ℕ) (w : X _⦋n + 1⦌ →₀ R) :
    (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R X)).d (n + 1) n).hom w =
      dA R X n w := by
  have e := AlternatingFaceMapComplex.obj_d_eq (F R X) n
  change ((AlternatingFaceMapComplex.obj (F R X)).d (n + 1) n).hom w = _
  rw [e, dA_apply]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [LinearMap.smul_apply]
  rw [← Int.cast_smul_eq_zsmul R]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

lemma dA_natural {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (w : X _⦋n + 1⦌ →₀ R) :
    dA R Y n (mapDomain (f.app _) w) = mapDomain (f.app _) (dA R X n w) := by
  rw [dA_apply, dA_apply, mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mapDomain_smul, ← mapDomain_comp, ← mapDomain_comp]
  congr 2
  funext x
  exact (NatTrans.naturality_apply f (SimplexCategory.δ i).op x).symm

end Chains

/-! ### The simplicial sets and maps -/

section Maps

variable (G : SimplicialObject (ModuleCat.{u} R))

/-- The zero endomorphism of `U G`. -/
def zM : U G ⟶ U G where
  app _ := ↾fun _ => 0
  naturality _ _ θ := by
    ext x
    exact (map_zero (G.map θ).hom).symm

@[simp] lemma zM_app {n : SimplexCategoryᵒᵖ} (x : (U G).obj n) : (zM G).app n x = 0 := rfl

/-- `U G × U G`. -/
abbrev X2 : SSet.{u} := U G ⊗ U G

/-- `U G × U G × U G`. -/
abbrev X3 : SSet.{u} := U G ⊗ (U G ⊗ U G)

/-- Addition `(x, y) ↦ x + y`. -/
def addM : X2 G ⟶ U G where
  app _ := ↾fun p => p.1 + p.2
  naturality _ _ θ := by
    ext p
    exact (map_add (G.map θ).hom p.1 p.2).symm

/-- The swap `(x, y) ↦ (y, x)`. -/
def swapM : X2 G ⟶ X2 G where
  app _ := ↾fun p => (p.2, p.1)
  naturality _ _ _ := rfl

/-- `(x, y, z) ↦ (x + y, z)`. -/
def psi2 : X3 G ⟶ X2 G where
  app _ := ↾fun p => (p.1 + p.2.1, p.2.2)
  naturality _ _ θ := by
    ext p
    exact Prod.ext (map_add (G.map θ).hom p.1 p.2.1).symm rfl

/-- `(x, y, z) ↦ (x, y + z)`. -/
def psi3 : X3 G ⟶ X2 G where
  app _ := ↾fun p => (p.1, p.2.1 + p.2.2)
  naturality _ _ θ := by
    ext p
    exact Prod.ext rfl (map_add (G.map θ).hom p.2.1 p.2.2).symm

/-- `(x, y) ↦ (0, y)`. -/
abbrev e21 : X2 G ⟶ X2 G := zM G ⊗ₘ 𝟙 (U G)

/-- `(x, y) ↦ (x, 0)`. -/
abbrev e12 : X2 G ⟶ X2 G := 𝟙 (U G) ⊗ₘ zM G

/-- `(x, y) ↦ (0, 0)`. -/
abbrev e22 : X2 G ⟶ X2 G := zM G ⊗ₘ zM G

lemma e21_app {n : SimplexCategoryᵒᵖ} (p : (X2 G).obj n) : (e21 G).app n p = (0, p.2) := rfl

lemma e12_app {n : SimplexCategoryᵒᵖ} (p : (X2 G).obj n) : (e12 G).app n p = (p.1, 0) := rfl

lemma e22_app {n : SimplexCategoryᵒᵖ} (p : (X2 G).obj n) : (e22 G).app n p = (0, 0) := rfl

/-- The cross term in `R[(X2 G)_n]`. -/
def crossT (n : ℕ) : Submodule R ((X2 G) _⦋n⦌ →₀ R) :=
  LinearMap.ker (lmapDomain R R ((e21 G).app (op ⦋n⦌))) ⊓
    LinearMap.ker (lmapDomain R R ((e12 G).app (op ⦋n⦌)))

lemma mem_crossT {n : ℕ} {w : (X2 G) _⦋n⦌ →₀ R} :
    w ∈ crossT G n ↔ mapDomain ((e21 G).app _) w = 0 ∧ mapDomain ((e12 G).app _) w = 0 := by
  simp only [crossT, Submodule.mem_inf, LinearMap.mem_ker, lmapDomain_apply]

/-- The cross term is `crossSub R (G_n)`. -/
lemma crossT_eq (n : ℕ) : crossT G n = crossSub R (G _⦋n⦌) := rfl

lemma mapDomain_e22_of_mem {n : ℕ} {w : (X2 G) _⦋n⦌ →₀ R} (hw : w ∈ crossT G n) :
    mapDomain ((e22 G).app _) w = 0 := by
  rw [show (⇑(ConcreteCategory.hom ((e22 G).app (op ⦋n⦌)))) =
    ⇑(ConcreteCategory.hom ((e21 G).app _)) ∘ ⇑(ConcreteCategory.hom ((e12 G).app _)) from rfl, mapDomain_comp, ((mem_crossT G).1 hw).2, mapDomain_zero]

lemma dA_mem_crossT {n : ℕ} {w : (X2 G) _⦋n + 1⦌ →₀ R} (hw : w ∈ crossT G (n + 1)) :
    dA R (X2 G) n w ∈ crossT G n := by
  rw [mem_crossT] at hw ⊢
  rw [← dA_natural, ← dA_natural, hw.1, hw.2, map_zero]
  exact ⟨rfl, rfl⟩

end Maps

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two
