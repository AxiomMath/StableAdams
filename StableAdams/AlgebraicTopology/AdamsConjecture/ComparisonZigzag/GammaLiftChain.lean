module

public import StableAdams.Topology.Homotopy.HomotopyPullback.KanReplacement
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.GammaLiftCospan
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.ArithmeticCospan

@[expose] public section

/-!
# The Kan-replacement comparison of canonical cospans

`kanReplCospan_app`: for a diagram `D : J ⥤ SSet`, the component at `j` of the map of homotopy
pullbacks `(kanReplCospan p D).hoPbNat` is `(canonCospan p).hoPbFunctor.map` of the unit
`D j ⟶ Sing |D j|`.
-/

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.BKRational

noncomputable section

universe w v w' v' u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable (p : ℕ) [Fact p.Prime] {J : Type w} [Category.{v} J] {J' : Type w'} [Category.{v'} J']
  {N G : J ⥤ SSet.{u}} {N' G' : J' ⥤ SSet.{u}} (f : N ⟶ G) (f' : N' ⟶ G') {j : J} {j' : J'}
  (a : N.obj j ⟶ N'.obj j') (g : G.obj j ⟶ G'.obj j') (sq : a ≫ f'.app j' = f.app j ≫ g)

theorem kanReplCospan_app (D : J ⥤ SSet.{u}) (j : J) :
    (kanReplCospan p D).hoPbNat.app j = (canonCospan p).hoPbFunctor.map (sSetTopAdj.unit.app (D.obj j)) := rfl

variable {E : J ⥤ SSet.{u}} {E' : J' ⥤ SSet.{u}} (η : G ⟶ E) (η' : G' ⟶ E')
  (bB : E ⟶ G ⋙ completionFunctor p) (bB' : E' ⟶ G' ⋙ completionFunctor p)
  (hB : 𝟙 N ≫ completionArrow p f = (f ≫ η) ≫ bB) (hB' : 𝟙 N' ≫ completionArrow p f' = (f' ≫ η') ≫ bB')
  (e : E.obj j ⟶ E'.obj j') (sqE : a ≫ (f' ≫ η').app j' = (f ≫ η).app j ≫ e)

end StableAdams.ArithmeticFractureSquare.ModP.Et
