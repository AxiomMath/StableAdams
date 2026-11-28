module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.DiskGLSystems
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.GeneralSystemSquares
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Γ-space with rigid sections of the points of the integral `(E, N)` system

`rigSObjFE F` is the normalized Γ-space with rigid sections of the `F`-points of `PZE`
(`basepointFixed_EN`, `constSymm_EN`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 40000000

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- **The Γ-space with rigid sections of `F`-points of the integral `(E, N)` system.** -/
abbrev rigSObjFE (F : Type) [Field F] : RigSObj.{0} :=
  ⟨normGraded PZE CT hDG (E0F F) hTT (eF F),
    normRigS CT hDG (E0F F) hTT (eF F) hRG (basepointFixed_EN ZB) (constSymm_EN ZB)⟩

variable (p : ℕ) [Fact p.Prime]

variable (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

end StableAdams.ArithmeticFractureSquare.PointNerve
