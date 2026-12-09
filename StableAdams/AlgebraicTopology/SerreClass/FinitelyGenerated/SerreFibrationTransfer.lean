module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Coefficients
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreSpectralSequence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral Serre finite-generation transfer for the total space

For `p : X ⟶ B` with `Sing p` a Kan fibration, `B` path connected and simply connected, `b₀ : B` and
`F = p⁻¹(b₀)`, with homology the actual `StableAdams.ArithmeticFractureSquare.SerreSS.singH Λ` and the actual Serre filtration
(`E Fl r a t` is the classical `E^{r+1}_{a, t-a}`):

* `subsingleton_E1_row`: a vanishing fibre group `H_b(F) = 0` kills the whole `E²` row `b`
  (`E²_{a,b} ≅ H_a(B; H_b F)`, constant coefficients);
* `integral_serre_total`: for `Λ = ULift.{u} ℤ` and `X` path connected, if every `H_i(B)` and every
  `H_i(F)` is finitely generated (`Module.Finite ℤ`), then so is every `H_n(X)`.

No finiteness of chain groups or spaces is assumed; the coefficient ring only needs
`AddGroup.FG Λ`.
-/

open CategoryTheory CategoryTheory.Limits StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.FieldDuality StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport SSet.modelCategoryQuillen HomotopicalAlgebra
  StableAdams.ArithmeticFractureSquare.SimplicialModel

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

section General

variable (Λ : Type u) [CommRing Λ] [Fact (AddGroup.FG Λ)]
  {X Bs : TopCat.{u}} (p : X ⟶ Bs) [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace Bs]
  [SimplyConnectedSpace Bs] (b₀ : Bs)

/-- **Vanishing rows**: `H_b(F) = 0` gives `E²_{a,b} ≅ H_a(B; H_b F) = 0`. -/
theorem subsingleton_E1_row (a b : ℕ) (hF : Subsingleton (singH Λ (fiberTop p b₀) b)) :
    Subsingleton (E (serreFiltration Λ p) 1 (a : ℤ) (a + b)) := by
  have hNH : Subsingleton (NH Λ b (TopCat.toSSet.obj (fiberTop p b₀))) :=
    (hcEquivHomology (singChains Λ (fiberTop p b₀)) b).symm.injective.subsingleton
  have hZ : IsZero (NH Λ b (TopCat.toSSet.obj (fiberTop p b₀))) := ModuleCat.isZero_of_subsingleton _
  have hC : IsZero (coeffH (R := Λ) (TopCat.toSSet.obj Bs) (NH Λ b (TopCat.toSSet.obj (fiberTop p b₀))) a) :=
    (HomologicalComplex.homologyFunctor _ _ a).map_isZero ((coeffFunctor (TopCat.toSSet.obj Bs)).map_isZero hZ)
  have hN := hC.of_iso (((TopCat.toSSet.obj Bs).homotopyEquivNormalizedChainComplex
    (NH Λ b (TopCat.toSSet.obj (fiberTop p b₀)))).toHomologyIso a).symm
  have : Subsingleton (((TopCat.toSSet.obj Bs).normalizedChainComplex
      (NH Λ b (TopCat.toSSet.obj (fiberTop p b₀)))).homology a) := ModuleCat.subsingleton_of_isZero hN
  exact (serreSecondPageConstant Λ b p b₀ a (monodromy_trivial Λ p b₀ b)).toEquiv.injective.subsingleton

end General

/-! ### The integral clauses -/

instance fact_fg_uliftInt_transfers : Fact (AddGroup.FG (ULift.{u} ℤ)) :=
  ⟨fg_of_addEquiv ULift.ringEquiv.symm.toAddEquiv ((fg_iff_moduleFinite).2 inferInstance)⟩

section Integral

variable {E B : TopCat.{u}} (p : E ⟶ B) [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace E]
  [PathConnectedSpace B] [SimplyConnectedSpace B] (b₀ : B)

/-- **Clause (1)** (integral): finitely generated base and fibre homology give finitely generated total
homology. -/
theorem integral_serre_total
    (hB : ∀ i, Module.Finite ℤ (singH (ULift.{u} ℤ) B i))
    (hF : ∀ i, Module.Finite ℤ (singH (ULift.{u} ℤ) (fiberTop p b₀) i)) (n : ℕ) :
    Module.Finite ℤ (singH (ULift.{u} ℤ) E n) :=
  Module.Finite.iff_addGroup_fg.2 (fg_total (ULift.{u} ℤ) p b₀ n
    (fun a _ => Module.Finite.iff_addGroup_fg.1 (hB a)) (fun b _ => Module.Finite.iff_addGroup_fg.1 (hF b)))

end Integral

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
