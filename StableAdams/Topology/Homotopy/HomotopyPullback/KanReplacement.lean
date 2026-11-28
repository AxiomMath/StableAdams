module

public import StableAdams.Topology.Homotopy.HomotopyPullback.CospanDiagramWhiskering
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The functorial Kan replacement of a diagram, as a map of arithmetic cospans

For a diagram `D : J ⥤ SSet` (arbitrary values, no Kan condition):

* `CospanDiag.natHom D α`: a natural transformation `α : G ⟶ G'` induces a map of restricted cospan
  diagrams `D.whisker G ⟶ D.whisker G'`, with `hoPbNat (D.natHom α) = whiskerRight α D.hoPbFunctor`
  (`hoPbNat_natHom`);
* `kanUnit D : D ⟶ D ⋙ |·| ⋙ Sing`, the natural Kan replacement, and
  `kanReplCospan p D`, the induced map from the canonical arithmetic cospan of `D` to that of its
  Kan replacement;
* `kanReplCospan_weq_legs`: at every object with a vertex, all three cospan components are weak
  equivalences (no finiteness hypothesis).
-/

open CategoryTheory Simplicial
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory SSet
open scoped Topology

noncomputable section

universe w v w' v' u

namespace StableAdams.ArithmeticFractureSquare.ModP

variable {J : Type w} [Category.{v} J] {K : Type w'} [Category.{v'} K]

/-- **A natural transformation induces a map of restricted cospan diagrams.** -/
@[simps]
def CospanDiag.natHom (D : CospanDiag.{w', v', u} K) {G G' : J ⥤ K} (α : G ⟶ G') :
    CospanDiagHom (D.whisker G) (D.whisker G') where
  a := Functor.whiskerRight α D.Y
  b := Functor.whiskerRight α D.B
  c := Functor.whiskerRight α D.C
  h1 := NatTrans.ext (funext fun j => D.r.naturality (α.app j))
  h2 := NatTrans.ext (funext fun j => D.l.naturality (α.app j))

lemma CospanDiag.hoPbNat_natHom (D : CospanDiag.{w', v', u} K) {G G' : J ⥤ K} (α : G ⟶ G') :
    (D.natHom α).hoPbNat = Functor.whiskerRight α D.hoPbFunctor := rfl

/-- **The natural Kan replacement** `D ⟶ D ⋙ |·| ⋙ Sing` of a diagram of simplicial sets. -/
@[simps]
def kanUnit (D : J ⥤ SSet.{u}) : D ⟶ D ⋙ SSet.toTop ⋙ TopCat.toSSet where
  app j := sSetTopAdj.unit.app (D.obj j)
  naturality _ _ φ := sSetTopAdj.unit.naturality (D.map φ)

variable (p : ℕ) [_root_.Fact p.Prime]

/-- **The Kan replacement as a map of canonical arithmetic cospans.** -/
abbrev kanReplCospan (D : J ⥤ SSet.{u}) :
    CospanDiagHom ((canonCospan p).whisker D)
      ((canonCospan p).whisker (D ⋙ SSet.toTop ⋙ TopCat.toSSet)) :=
  (canonCospan p).natHom (kanUnit D)

/-- **All three cospan legs of the Kan replacement are weak equivalences** at every object with a
vertex. -/
theorem kanReplCospan_weq_legs (D : J ⥤ SSet.{u}) (j : J) (x : (D.obj j) _⦋0⦌) :
    IsCubicalWeakEquivalence ((kanReplCospan p D).a.app j).hom ∧
      IsCubicalWeakEquivalence ((kanReplCospan p D).b.app j).hom ∧
      IsCubicalWeakEquivalence ((kanReplCospan p D).c.app j).hom := by
  have hu := KanQuillen.isWeakEquivalence_unit (D.obj j)
  refine ⟨?_, ?_, ?_⟩
  · exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
      (weq_ratCompletion_map _ hu x)
  · exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
      (weq_ratCompletion_completion_map p _ hu x)
  · exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
      (weq_completion_map p _ hu x)

end StableAdams.ArithmeticFractureSquare.ModP
