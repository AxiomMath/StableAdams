module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ActionNerve
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Conjugation transformations between functors into an action category

For a continuous right action `α` of a group `G` on `Y` and two continuous internal functors `F, G'` from a
continuous internal category `C` into the action category `Y ⋊ G`:

* **`conjNatTrans`**: a continuous label map `a : C₀ → G` with `F(c) · a(c) = G'(c)` and, on every arrow `f`,
  `lab F(f) · a(tgt f) = a(src f) · lab G'(f)`, is a continuous natural transformation `F ⇒ G'` (component
  `(F(c), a(c))`). With `ContNatTrans.singHomotopy` it gives the simplicial homotopy `B_sing F ≃ B_sing G'`.
  This is the shape of the GL⁺ reset of the glMay → rigid clause-(3) comparison: the component is the inverse of
  the comparison coordinates.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {C : ContArrowCat.{0}} {Y H : Type} [TopologicalSpace Y] [Group H] [TopologicalSpace H]
  (β : ContRightAction Y H)

/-- The label of an arrow of an action category. -/
abbrev lab (p : β.actionCat.Mor) : H := (show Y × H from p).2

/-- **The conjugation transformation.** -/
def conjNatTrans (F G' : ContArrowFunctor C β.actionCat) (a : C.Ob → H) (ha : Continuous a)
    (hobj : ∀ c, β.act (F.obMap c) (a c) = G'.obMap c)
    (hmor : ∀ f : C.Mor, lab β (F.morMap f) * a (C.tgt f) = a (C.src f) * lab β (G'.morMap f)) :
    ContArrowFunctor.ContNatTrans F G' where
  app c := show Y × H from (F.obMap c, a c)
  continuous_app := by
    have := C.cgOb
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff C.Ob (Y × H) _).1
      (F.continuous_obMap.prodMk ha)
  src_app _ := rfl
  tgt_app c := hobj c
  naturality f := by
    change (show Y × H from ((show Y × H from F.morMap f).1, lab β (F.morMap f) * a (C.tgt f))) =
      show Y × H from (F.obMap (C.src f), a (C.src f) * lab β (G'.morMap f))
    rw [hmor f]
    exact congrArg (fun y => (show Y × H from (y, a (C.src f) * lab β (G'.morMap f)))) (F.src_morMap f)

/-- **The homotopy of a conjugation transformation.** -/
abbrev conjHomotopy (F G' : ContArrowFunctor C β.actionCat) (a : C.Ob → H) (ha : Continuous a)
    (hobj : ∀ c, β.act (F.obMap c) (a c) = G'.obMap c)
    (hmor : ∀ f : C.Mor, lab β (F.morMap f) * a (C.tgt f) = a (C.src f) * lab β (G'.morMap f)) :
    SSet.Homotopy F.singNerveMap G'.singNerveMap :=
  (conjNatTrans β F G' a ha hobj hmor).singHomotopy

end StableAdams.SectionedFibrationClassification.FracQ
