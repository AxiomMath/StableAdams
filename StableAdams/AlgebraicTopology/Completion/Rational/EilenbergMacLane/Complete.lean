module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Dold–Kan model of Eilenberg–Mac Lane spaces

* `emModule V n = Γ(V[n])`: Mathlib's Dold–Kan inverse `CategoryTheory.Abelian.DoldKan.Γ`
  applied to the chain complex `V[n] = (HomologicalComplex.single _ (ComplexShape.down ℕ) n).obj V`
  (`shiftV V n`), for an `R`-module `V : ModuleCat.{u} R`. Its underlying simplicial set is
  `K(V, n) = KV V n = U (emModule V n)`.
* `mooreEmIso`, `emHomologySelf`, `isZero_emHomology`: the normalized Moore complex of `Γ(V[n])` is
  `V[n]`, so its homology is `V` in degree `n` and zero in every other degree.
* `em_pi_subsingleton`, `em_piZero_subsingleton`: `π_j K(V, n)` is trivial for `j ≥ 1`, `j ≠ n`, at
  every vertex, and `K(V, n)` is connected for `n ≥ 1`.
* `isRatHomologyEquiv_of_isWeakEquivalence`: a weak equivalence of simplicial sets is a rational
  homology equivalence.
* `ratTensor A`: `ℚ ⊗ A` as a `ULift ℚ`-module, for an abelian group `A`; `resInt M`: a simplicial
  `ULift ℚ`-module regarded as a simplicial abelian group.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u w

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory KanCx StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.SphereDegree

/-! ### The Dold–Kan model of `K(V, n)` -/

section Model

variable {R : Type w} [CommRing R]

/-- The chain complex `V[n]`. -/
abbrev shiftV (V : ModuleCat.{u} R) (n : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℕ) n).obj V

/-- **The simplicial module `Γ(V[n])`**, whose underlying simplicial set is `K(V, n)`. -/
def emModule (V : ModuleCat.{u} R) (n : ℕ) : SimplicialObject (ModuleCat.{u} R) :=
  CategoryTheory.Abelian.DoldKan.Γ.obj (shiftV V n)

/-- The simplicial set `K(V, n)`. -/
abbrev KV (V : ModuleCat.{u} R) (n : ℕ) : SSet.{u} := SimplicialModel.U (emModule V n)

/-- `N Γ(V[n]) ≅ V[n]` (counit of Dold–Kan). -/
def mooreEmIso (V : ModuleCat.{u} R) (n : ℕ) : moore (emModule V n) ≅ shiftV V n :=
  CategoryTheory.Abelian.DoldKan.equivalence.counitIso.app (shiftV V n)

/-- The Moore homology of `Γ(V[n])` in degree `n` is `V`. -/
def emHomologySelf (V : ModuleCat.{u} R) (n : ℕ) : (moore (emModule V n)).homology n ≅ V :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (mooreEmIso V n) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) n V

theorem isZero_emHomology (V : ModuleCat.{u} R) {n k : ℕ} (hk : k ≠ n) :
    IsZero ((moore (emModule V n)).homology k) :=
  (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) n V k hk).of_iso
    ((HomologicalComplex.homologyFunctor _ _ k).mapIso (mooreEmIso V n))

lemma subsingleton_of_isZero {M : ModuleCat.{u} R} (h : IsZero M) : Subsingleton M :=
  (ModuleCat.isZero_iff_subsingleton).1 h

/-- **`π_j K(V, n)` is trivial for `j ≥ 1`, `j ≠ n`**, at every vertex. -/
theorem em_pi_subsingleton (V : ModuleCat.{u} R) {n j : ℕ} (hj : j + 1 ≠ n)
    (a : (KV V n) _⦋0⦌) : Subsingleton (π (KV V n) (j + 1) a) :=
  haveI := subsingleton_of_isZero (isZero_emHomology V hj)
  (vertexEquiv (emModule V n) j a).injective.subsingleton

/-- **`K(V, n)` is connected for `n ≥ 1`**: `π₀` is a single point. -/
theorem em_piZero_subsingleton (V : ModuleCat.{u} R) {n : ℕ} (hn : 0 < n) :
    Subsingleton (π₀ (KV V n)) :=
  haveI := subsingleton_of_isZero (isZero_emHomology V (Nat.pos_iff_ne_zero.1 hn).symm)
  (piZeroEquiv (emModule V n)).injective.subsingleton

end Model

/-! ### Weak equivalences are rational homology equivalences -/

/-- A weak equivalence is a rational homology equivalence. -/
theorem isRatHomologyEquiv_of_isWeakEquivalence {Z Z' : SSet.{u}} (g : Z ⟶ Z')
    (hg : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g) : IsRatHomologyEquiv g := fun n =>
  (quasiIsoAt_iff_isIso_homologyMap _ n).1
    ((quasiIso_chainComplexMap_of_weakEquivalence g hg Qu.{u}).quasiIsoAt n)

/-! ### Extension and restriction of scalars along `ℤ → ULift ℚ` -/

section IntegralEM

open TensorProduct

/-- `ℚ ⊗ A` as a `ULift ℚ`-module (extension of scalars), for an abelian group `A`. -/
abbrev ratTensor (A : ModuleCat.{u} ℤ) : ModuleCat.{u} Qu.{u} :=
  (ModuleCat.extendScalars (algebraMap ℤ Qu.{u})).obj A

/-- A simplicial `ULift ℚ`-module regarded as a simplicial abelian group. -/
abbrev resInt (M : SimplicialObject (ModuleCat.{u} Qu.{u})) : SimplicialObject (ModuleCat.{u} ℤ) :=
  M ⋙ ModuleCat.restrictScalars (algebraMap ℤ Qu.{u})

end IntegralEM

end StableAdams.ArithmeticFractureSquare.BKCompleteness
