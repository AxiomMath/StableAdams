module

public import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.Additive
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.MappingModule
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exponents along the Tot tower of a linear cosimplicial simplicial set in characteristic `p`

For a ring `R` with `(p : R) = 0` and a cosimplicial simplicial set `Z` with a linear structure
over `R`:

* `pow_eq_one_π_U`, `pow_eq_one_of_iso`: the positive homotopy groups of (anything isomorphic to)
  the underlying simplicial set of a simplicial `R`-module have exponent dividing `p`;
* `pow_eq_one_of_fibration`: in a Kan fibration, exponents multiply along the long exact
  sequence;
* `tot0ModIsoR`: `Tot_0 Z ≅ U M^0`;
* **`pow_eq_one_totS`**: every positive homotopy group of `Tot_s Z` has exponent dividing
  `p ^ (s + 1)`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.BKCoefficient StableAdams.ArithmeticFractureSquare.Reedy SSet.modelCategoryQuillen

section Module

variable {R : Type u} [Ring R] (p : ℕ) (hp : (p : R) = 0)

include hp in
/-- **The positive homotopy groups of a simplicial `R`-module have exponent `p`.** -/
theorem pow_eq_one_π_U (G : SimplicialObject (ModuleCat.{u} R)) (n : ℕ)
    (a : (SimplicialModel.U G) _⦋0⦌) (x : KanCx.π (SimplicialModel.U G) (n + 1) a) :
    x ^ p = 1 := by
  apply (vertexMulEquiv G n a).injective
  rw [map_pow, map_one]
  change Multiplicative.ofAdd (p • Multiplicative.toAdd (vertexMulEquiv G n a x)) =
    Multiplicative.ofAdd 0
  rw [← Nat.cast_smul_eq_nsmul R, hp, zero_smul]

include hp in
theorem pow_eq_one_of_iso {F : SSet.{u}} [KanComplex F] {G : SimplicialObject (ModuleCat.{u} R)}
    (e : F ≅ SimplicialModel.U G) (n : ℕ) (v : F _⦋0⦌) (x : KanCx.π F (n + 1) v) : x ^ p = 1 := by
  apply (piMulEquivOfIso e n v).injective
  rw [map_pow, map_one]
  exact pow_eq_one_π_U p hp G n _ _

end Module

/-- **Exponents multiply along a Kan fibration.** -/
theorem pow_eq_one_of_fibration {E B : SSet.{u}} (q : E ⟶ B) [Fibration q] [KanComplex E]
    [KanComplex B] (e : E _⦋0⦌) (k a b : ℕ)
    (hB : ∀ y : KanCx.π B (k + 1) (q.app _ e), y ^ a = 1)
    (hF : ∀ z : KanCx.π (fibre q (q.app _ e) : SSet.{u}) (k + 1) (fibreBase q e), z ^ b = 1)
    (x : KanCx.π E (k + 1) e) : x ^ (a * b) = 1 := by
  have h1 : KanCx.mapπ q rfl (x ^ a) = 1 := by
    change KanCx.mapπHom q rfl (x ^ a) = 1
    rw [map_pow]
    exact hB _
  obtain ⟨y, hy⟩ := (mapπ_p_eq_one_iff (p := q) (x ^ a)).1 h1
  rw [pow_mul, ← hy]
  change (KanCx.mapπHom (fibre q (q.app _ e)).ι rfl y) ^ b = 1
  rw [← map_pow, hF, map_one]

section Linear

variable {R : Type u} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)

/-- `Tot_0 Z ≅ Z^0 ≅ U M^0`. -/
def tot0ModIsoR : (TotS 0).obj Z ≅ SimplicialModel.U (L.M 0) :=
  asIso (totStageTop Z 0) ≪≫ mapSZeroIso _ ≪≫ (L.e 0).symm

variable (p : ℕ) (hp : (p : R) = 0)

include hp in
/-- **Every positive homotopy group of `Tot_s Z` has exponent dividing `p ^ (s + 1)`.** -/
theorem pow_eq_one_totS (s : ℕ) :
    letI := totS_kanComplex (reedyFib_of_linear L) s
    ∀ (k : ℕ) (v : ((TotS s).obj Z) _⦋0⦌) (x : KanCx.π ((TotS s).obj Z) (k + 1) v),
      x ^ (p ^ (s + 1)) = 1 := by
  induction s with
  | zero =>
    let _ := totS_kanComplex (reedyFib_of_linear L) 0
    intro k v x
    rw [zero_add, pow_one]
    exact pow_eq_one_of_iso p hp (tot0ModIsoR L) k v x
  | succ s ih =>
    let _ := totS_kanComplex (reedyFib_of_linear L) s
    let _ := totS_kanComplex (reedyFib_of_linear L) (s + 1)
    have := (totSSucc_fibration (reedyFib_of_linear L) s).2
    intro k e x
    have hfib := totSSuccFibreModIso L s e
    rw [pow_succ]
    exact pow_eq_one_of_fibration ((totSSucc s).app Z) e k _ _ (ih k _)
      (pow_eq_one_of_iso p hp hfib k _) x

end Linear

end StableAdams.ArithmeticFractureSquare.ModP
