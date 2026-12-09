module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLegs
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.RealizationModel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base vertices for the Adams ladder

All base vertices come from one degree-zero point of the terminal LFT simplicial scheme
`terminalLFT`: the identity section of `Spec ℂ` (`terminalPoint`). It is transported along natural
maps: the completion unit into `ptsF` (`completedPointBaseVertex`), then `etaN` with the completion
pairing (`pairingBaseVertex`), `alphaTildeN` (`etaleBaseVertex`), `pointN`, `tgtN` and `realN`; on
the uncompleted side, `constSingular`, `cNat` and `unitTop`.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

/-- The terminal LFT simplicial scheme. -/
abbrev terminalLFT : LFTSimp := termC lftC lft_hT

/-- The identity section of `Spec ℂ`, the degree-zero point of the terminal point nerve. -/
def terminalPoint : (ptDiscFunctor.obj (IsLFT.ι.obj terminalLFT)).obj (op ⦋0⦌) :=
  (⟨𝟙 _, (Category.id_comp _).trans rfl⟩ : Pt (((IsLFT.ι.obj terminalLFT).obj (op ⦋0⦌)).hom))

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p

/-- The completed terminal point. -/
def completedPointBaseVertex : Vtx (ptsF Cp) :=
  ULift.up ((StableAdams.ArithmeticFractureSquare.Totalization.completionUnit₀ p
    (ptDiscFunctor.obj (IsLFT.ι.obj terminalLFT))).app (op ⦋0⦌) terminalPoint)

/-- Its lift through `Map(K, SÉt)`, by the completion pairing. -/
def pairingBaseVertex : Vtx (setF Cp ⋙ ihom (etC ℂ Cp (constSpec ℂ))) :=
  ((etaN Cp (EtaLift.completionNaturalPairing₀ p)).app terminalLFT).app (op ⦋0⦌) (completedPointBaseVertex p)

/-- Its image under `α̃`. -/
def etaleBaseVertex : Vtx (etF Cp ⋙ ihom (etC ℂ Cp (constSpec ℂ))) :=
  ((alphaTildeN Cp).app terminalLFT).app (op ⦋0⦌) (pairingBaseVertex p)

/-- The point leg. -/
def markL : Vtx (liftF Cp) :=
  ((pointN Cp).app terminalLFT).app (op ⦋0⦌) (completedPointBaseVertex p)

/-- The target leg. -/
def markH : Vtx (tgtF Cp) :=
  ((tgtN Cp).app terminalLFT).app (op ⦋0⦌) (markL p)

/-- The realization leg. -/
def markR : Vtx (singularAnalyticRealization Cp) :=
  ((realN Cp).app terminalLFT).app (op ⦋0⦌) (markL p)

/-- The uncompleted constant singular mark. -/
def mark0 : Vtx (diagF (𝟭 SSet.{0})) :=
  ULift.up ((constSingular.app (IsLFT.ι.obj terminalLFT)).app (op ⦋0⦌) terminalPoint)

/-- The uncompleted realization mark, by `cNat`. -/
def analyticBaseVertex : Vtx (singularAnalyticRealization (𝟭 SSet.{0})) :=
  ((cNat (𝟭 SSet.{0})).app terminalLFT).app (op ⦋0⦌) mark0

variable (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
