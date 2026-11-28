module

public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplexConvergence
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.LocalCoefficientHomology
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Serre spectral sequence of a Serre fibration (filtered-chain model)

For a map `p : X ⟶ B` of topological spaces whose singular map `Sing p` is a Kan fibration:

* the **Serre filtration** of the normalized singular chains `N_*(Sing X; R)` is the base skeletal
  filtration of `Sing p` (`serreFiltration`), first quadrant (`serreFiltration_firstQuadrant`);
* the pages are `serrePage R p r a b = E^{r+1}_{a,b}` (page index `r` is page `r + 1`), and they
  vanish outside the first quadrant (`serrePage_eq_zero`);
* `E²_{a,b} ≅ H_a(B; ℋ_b)` with `ℋ_b` the monodromy local system: the homology of the
  normalized twisted chains of `Sing p` (`serreSecondPage`);
* the abutment `H_n(X; R) = Hc (singChains R X) n` carries the finite exhaustive filtration
  `0 = F_{-1} ⊆ F_0 ⊆ ⋯ ⊆ F_n = H_n` (`serreFH_finite`) whose graded pieces are `E^∞`
  (`serreEinfEquiv`); no finite-type hypothesis.
-/

open CategoryTheory Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
 StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.FilteredSpectral
  StableAdams.ArithmeticFractureSquare.FieldDuality

variable (R : Type u) [CommRing R]

/-- Normalized singular chains `N_*(Sing X; R)` of a space. -/
abbrev singChains (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (TopCat.toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)

/-- Singular homology `H_n(X; R)`, computed by normalized singular chains. -/
abbrev singH (X : TopCat.{u}) (n : ℕ) := Hc (singChains R X) n

/-! ### Reindexing -/

section Cast

variable {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C)

lemma castE_trans {r : ℕ} {a a' a'' : ℤ} {N N' N'' : ℕ} (ha : a = a') (hN : N = N')
    (ha' : a' = a'') (hN' : N' = N'') (e : E Fl r a N) :
    castE R Fl ha' hN' (castE R Fl ha hN e) = castE R Fl (ha.trans ha') (hN.trans hN') e := by
  subst ha hN ha' hN'
  rfl

lemma dr_castE {r : ℕ} {a a' : ℤ} {N N' : ℕ} (ha : a = a') (hN : N = N') (e : E Fl r a N) :
    dr Fl r a' N' (castE R Fl ha hN e) =
      castE R Fl (by rw [ha]) (by rw [hN]) (dr Fl r a N e) := by
  subst ha hN
  rfl

end Cast

variable {X B : TopCat.{u}} (p : X ⟶ B)

/-! ### The Serre filtration and its pages -/

/-- **The Serre filtration** of `N_*(Sing X; R)`: the base skeletal filtration of `Sing p`,
`F_a = N_*((Sing p)⁻¹(sk_a Sing B))`. -/
abbrev serreFiltration : Filtration (singChains R X) :=
  baseFiltration (TopCat.toSSet.map p) R

/-- The Serre filtration is first quadrant: `F_a = 0` for `a < 0`, `F_n N_n = N_n`. -/
theorem serreFiltration_firstQuadrant : FirstQuadrant (serreFiltration R p) :=
  baseFiltration_firstQuadrant _ R

/-- The page `E^{r+1}_{a,b}` (base degree `a`, fibre degree `b`, total degree `a + b`). -/
abbrev serrePage (r a b : ℕ) : Type u := E (serreFiltration R p) r (a : ℤ) (a + b)

/-- **First quadrant**: `E^{r+1}_{a,n} = 0` for `a < 0` and for `a > n` (`b < 0`). -/
theorem serrePage_eq_zero {r : ℕ} {a : ℤ} {n : ℕ} (h : a < 0 ∨ (n : ℤ) < a)
    (e : E (serreFiltration R p) r a n) : e = 0 :=
  h.elim (fun h => E_eq_zero_of_neg (serreFiltration_firstQuadrant R p) h e)
    (fun h => E_eq_zero_of_gt (serreFiltration_firstQuadrant R p) h e)

/-! ### The second page -/

section SecondPage

variable [Fibration (TopCat.toSSet.map p)]

/-- **`E²_{a,b} ≅ H_a(B; ℋ_b)`**, local-coefficient homology computed by the normalized twisted
chains of the Kan fibration `Sing p` (coefficients `H_b((Sing p)⁻¹(σ(0)); R)`, differential with
the edge transport on the zeroth face). -/
def serreSecondPage (a b : ℕ) :
    serrePage R p 1 a b ≃ₗ[R] Hc (twistedChains R b (TopCat.toSSet.map p)) a :=
  secondPageEquiv R (TopCat.toSSet.map p) a b

end SecondPage

/-! ### Convergence -/

/-- The abutment filtration `F_a H_n(X; R)`: classes of cycles over the `a`-skeleton of `Sing B`. -/
abbrev serreFH (a : ℤ) (n : ℕ) : Submodule R (singH R X n) := FH (serreFiltration R p) a n

/-- `E^∞_{a,b}`, realized as the page `E^{a+b+2}_{a,b}`. -/
abbrev serreEinf (a b : ℕ) : Type u := Einf (serreFiltration R p) (a : ℤ) (a + b)

/-- **The filtration of the abutment is finite and exhaustive**: `F_{-1} H_n = 0`, it is
increasing, and `F_n H_n = H_n`. -/
theorem serreFH_finite (n : ℕ) :
    serreFH R p (-1) n = ⊥ ∧ (∀ a b : ℤ, a ≤ b → serreFH R p a n ≤ serreFH R p b n) ∧
      serreFH R p n n = ⊤ :=
  ⟨FH_neg (serreFiltration_firstQuadrant R p) (by norm_num) n, fun _ _ h => FH_mono h n,
    FH_top (serreFiltration_firstQuadrant R p) n⟩

/-- **Convergence**: `E^∞_{a,b} ≅ F_a H_{a+b}(X; R) / F_{a-1} H_{a+b}(X; R)`, a surviving cycle
going to its homology class. -/
def serreEinfEquiv (a b : ℕ) :
    serreEinf R p a b ≃ₗ[R] SubQuot (serreFH R p a (a + b)) (serreFH R p ((a : ℤ) - 1) (a + b)) :=
  EinfEquiv (serreFiltration_firstQuadrant R p) (a : ℤ) (a + b) (by omega) (by push_cast; omega)

end StableAdams.ArithmeticFractureSquare.SerreSS
