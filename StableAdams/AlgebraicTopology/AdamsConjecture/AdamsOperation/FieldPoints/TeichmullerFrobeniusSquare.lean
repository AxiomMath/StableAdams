module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RingMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Teichmüller–Frobenius square on the points of the full nerves

A ring map `φ : F →+* F'` acts on point functors by precomposition with `Spec φ`
(`preNat φ : E0F F ⟶ E0F F'`, natural in every map of simplicial schemes). On the points of every
full nerve, the Teichmüller arrow `teichDiag E J` intertwines the `q`-power Frobenius of
`\overline{𝔽}_q` with the Adams automorphism `E.ψ` of `ℂ` (`teichDiag_adams`, from
`teichRigPts_adams` and `teichRigPts_univ`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

variable {F F' : Type} [Field F] [Field F']

/-- **Precomposition with `Spec φ`** on the point functors. -/
def preNat (φ : F →+* F') : E0F F ⟶ E0F F' :=
  Functor.whiskerLeft CT.ι ((Functor.whiskeringRight _ _ _).map (coyoneda.map (specOv φ).op))

lemma preNat_app (φ : F →+* F') (X : CT.FullSubcategory) :
    (preNat φ).app X = Functor.whiskerLeft X.obj (coyoneda.map (specOv φ).op) := rfl

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- **The Teichmüller–Frobenius square on the points of the full nerves.** -/
theorem teichDiag_adams {n : ℕ} (J : Fin n → ℕ) :
    teichDiag E J ≫ Functor.whiskerLeft (PZ.diagN J) (coyoneda.map (specOv E.ψ.toRingHom).op) =
      Functor.whiskerLeft (PZ.diagN J) (coyoneda.map (specOv (frobenius (Fqbar q) q)).op) ≫ teichDiag E J := by
  rw [← teichRigPts_univ]
  exact teichRigPts_adams E J Finset.univ

end StableAdams.ArithmeticFractureSquare.PointNerve
