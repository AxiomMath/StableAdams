module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.SmashComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.SimplyConnected
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized quotient fibre and the sphere `𝕊^{2N}`

For a base vertex `y` of `B = B_I` and the retractive rigid quotient `Q = E_A ⊔_L B` (with `QF = Sing ∏_t V_t / W`):

* `quotIncl y : QF ⟶ Q`: the strict fibre inclusion (the trivialization `quotTriv` at the vertex,
  `quotIncl_app`);
* `qfToSphere`, **`isCubicalWeakEquivalence_qfToSphere`**: for a block with a positive-rank index,
  `|QF| → 𝕊^{2N}`, the actual singular counit after the realization of `qfSphere`, is a cubical weak
  equivalence.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n)) (y : BB I _⦋0⦌)

/-- The strict fibre inclusion `QF ⟶ Q` over the base vertex `y`. -/
def quotIncl : quotFibre I A ⟶ rigidQuot I A :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const Untwist.v0) ≫ quotTriv I A y

theorem quotIncl_app {k : ℕ} (a : quotFibre I A _⦋k⦌) :
    (quotIncl I A y).app _ a = (quotTriv I A y).app _ (a, (SSet.const Untwist.v0 : quotFibre I A ⟶ Δ[0]).app _ a) :=
  rfl

/-- The map `|QF| → 𝕊^{2N}`: the realization of `qfSphere` followed by the actual singular counit. -/
def qfToSphere [Nonempty (PosIdx I A)] : C(|quotFibre I A|, CS (Fin (smashN I A))) :=
  (sSetTopAdj.counit.app (TopCat.of (CS (Fin (smashN I A))))).hom.comp (SSet.toTop.map (qfSphere I A)).hom

/-- **`|QF| → 𝕊^{2N}` is a cubical weak equivalence.** -/
theorem isCubicalWeakEquivalence_qfToSphere [Nonempty (PosIdx I A)] :
    IsCubicalWeakEquivalence (qfToSphere I A) :=
  show IsCubicalWeakEquivalence ((sSetTopAdj.counit.app (TopCat.of (CS (Fin (smashN I A))))).hom.comp
    (SSet.toTop.map (qfSphere I A)).hom) from
  (isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence _
      (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit (TopCat.of (CS (Fin (smashN I A)))))).comp
    (isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence _ (isWeakEquivalence_qfSphere_of_pos I A))

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
