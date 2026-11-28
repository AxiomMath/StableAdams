module

public import StableAdams.Topology.Homotopy.HomotopyPullback.CospanDiagram
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Natural comparison of cospan diagrams

For natural comparisons of cospans of diagrams:

* `CospanDiag.whisker D G`: a cospan diagram restricted along `G : J ⥤ K`, with
  `hoPbFunctor (D.whisker G) = G ⋙ hoPbFunctor D` (`hoPbFunctor_whisker`), so that
  `hoPbFunctor ((canonCospan p).whisker G) = G ⋙ pbUFunctor p` (`hoPbFunctor_canonCospan_whisker`);
* `CospanDiagHom.id`, `CospanDiagHom.comp`, and functoriality of the induced map of homotopy
  pullbacks (`hoPbNat_id`, `hoPbNat_comp`).
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped Topology

noncomputable section

universe w v w' v' u

namespace StableAdams.ArithmeticFractureSquare.ModP

variable {J : Type w} [Category.{v} J] {K : Type w'} [Category.{v'} K]

namespace CospanDiag

/-- **A cospan diagram restricted along a functor.** -/
def whisker (D : CospanDiag.{w', v', u} K) (G : J ⥤ K) : CospanDiag.{w, v, u} J where
  Y := G ⋙ D.Y
  B := G ⋙ D.B
  C := G ⋙ D.C
  r := Functor.whiskerLeft G D.r
  l := Functor.whiskerLeft G D.l

lemma hoPbFunctor_whisker (D : CospanDiag.{w', v', u} K) (G : J ⥤ K) :
    (D.whisker G).hoPbFunctor = G ⋙ D.hoPbFunctor := rfl

lemma hoPbFunctor_canonCospan_whisker (p : ℕ) [Fact p.Prime] (G : J ⥤ SSet.{u}) :
    ((canonCospan p).whisker G).hoPbFunctor = G ⋙ pbUFunctor p := rfl

end CospanDiag

namespace CospanDiagHom

/-- The identity cospan map. -/
@[simps]
def id (D : CospanDiag.{w, v, u} J) : CospanDiagHom D D where
  a := 𝟙 _
  b := 𝟙 _
  c := 𝟙 _
  h1 := by simp
  h2 := by simp

/-- Composition of cospan maps. -/
@[simps]
def comp {D D' D'' : CospanDiag.{w, v, u} J} (F : CospanDiagHom D D') (G : CospanDiagHom D' D'') :
    CospanDiagHom D D'' where
  a := F.a ≫ G.a
  b := F.b ≫ G.b
  c := F.c ≫ G.c
  h1 := by rw [Category.assoc, G.h1, ← Category.assoc, F.h1, Category.assoc]
  h2 := by rw [Category.assoc, G.h2, ← Category.assoc, F.h2, Category.assoc]

lemma hoPbNat_id (D : CospanDiag.{w, v, u} J) : (id D).hoPbNat = 𝟙 D.hoPbFunctor := by
  ext j z
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl rfl)))

lemma hoPbNat_comp {D D' D'' : CospanDiag.{w, v, u} J} (F : CospanDiagHom D D')
    (G : CospanDiagHom D' D'') : (F.comp G).hoPbNat = F.hoPbNat ≫ G.hoPbNat := by
  ext j z
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl rfl)))

variable {D D' : CospanDiag.{w, v, u} J} (F : CospanDiagHom D D') (j : J)

end CospanDiagHom

end StableAdams.ArithmeticFractureSquare.ModP
