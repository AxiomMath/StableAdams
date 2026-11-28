module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.GeneralSystemSquares
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.CompletedPoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed points Γ-space with rigid sections of an arbitrary integral system

`rigSObjFCUG P hpt hcs p F : RigSObj.{1}` is the completed (and universe-lifted) normalized Γ-space
with rigid sections of the `F`-points of an integral system `P` with fixed basepoints and
grade-constant symmetry (`rigSObjFCU` is the `(S, N)` case).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable {P' : GradedPermCat (Over specC)} {P : GradedPermCat (Over ZB)} (β : BCHom πZ P' P)
  (hX : ∀ i s, IsPullback (β.φX i s).left ((P'.X i).obj s).hom ((P.X i).obj s).hom πZ)
  (hG : ∀ i, IsPullback (β.φG i).left (P'.G i).hom (P.G i).hom πZ)
  (hP' : GoodFactors P') (hpt' : P'.BasepointFixed) (hpt : P.BasepointFixed)
  (hcs' : ConstSymm P') (hcs : ConstSymm P)

variable (p : ℕ) [Fact p.Prime]

variable (P) in
/-- **The completed Γ-space with rigid sections of the `F`-points of the integral system `P`, in universe `1`.** -/
abbrev rigSObjFCUG (F : Type) [Field F] : RigSObj.{1} :=
  ⟨normGraded P CT hDG (E0F F ⋙ compU p) hTT (eFCU p F),
    normRigS CT hDG (E0F F ⋙ compU p) hTT (eFCU p F) hRG hpt hcs⟩

variable (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

end StableAdams.ArithmeticFractureSquare.PointNerve
