module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.EnrichedCategory
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Right
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.ContractibleUnion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.HomIso
import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftRightHom
import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftPrismWeaklyContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Right cones are gadgets

The
rigidified right cone hom `𝔖Rⁿ(0, 1)` is weakly contractible (so `Rⁿ` belongs to the gadget
category `𝒢` of the conventions: `𝔖Y(0, 1) → *` is a Kan–Quillen weak equivalence), and every
`Sⁿ₊` is weakly contractible.

* `wcontr_iff_univ`: the two weak-contractibility predicates of the project (`SignedWordHammockDiagram.ThmA.WContr`,
  map to `Δ[0]`; `Univ.ContrUnionU.WContr`, map to the chosen terminal object) agree;
* **`rc_gadget n : WContr 𝔖Rⁿ(r0, r1)`**, via `rconeIso`, `spIsoL` and `wcontr_Sp`;
* `spU_wcontr`: `Sⁿ₊` is weakly contractible.
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

lemma toPt_eq_terminal (X : SSet.{u}) :
    SignedWordHammockDiagram.ThmA.toPt X = terminal.from X ≫ (terminalIsTerminal.uniqueUpToIso
      SSet.stdSimplex.isTerminalObj₀).hom :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **The two weak contractibility predicates agree.** -/
theorem wcontr_iff_univ (X : SSet.{u}) :
    SignedWordHammockDiagram.ThmA.WContr X ↔ StableAdams.SectionedFibrationClassification.Univ.ContrUnionU.WContr X := by
  unfold SignedWordHammockDiagram.ThmA.WContr StableAdams.SectionedFibrationClassification.Univ.ContrUnionU.WContr
  rw [toPt_eq_terminal]
  constructor
  · intro h
    exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) h
  · intro h
    exact h.comp (SSetW.isWeakEquivalence_of_isIso _)

lemma wcontr_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (h : SignedWordHammockDiagram.ThmA.WContr Y) :
    SignedWordHammockDiagram.ThmA.WContr X :=
  SignedWordHammockDiagram.ThmA.wcontr_of_weak e.hom (SSetW.isWeakEquivalence_of_isIso _) h

/-- **`Sⁿ₊` (normal flags, any universe) is weakly contractible.** -/
theorem spU_wcontr (n : ℕ) : SignedWordHammockDiagram.ThmA.WContr (StableAdams.SectionedFibrationClassification.CoherentMapRes.SpU.{u} n) :=
  wcontr_of_iso (StableAdams.SectionedFibrationClassification.Univ.CoherentMapResU.spIsoL n)
    ((wcontr_iff_univ _).2 (StableAdams.SectionedFibrationClassification.Univ.PrismWeakU.wcontr_Sp n))

/-- **The right cone is a gadget**: `𝔖Rⁿ(r0, r1)` is weakly contractible. -/
theorem rc_gadget (n : ℕ) :
    SignedWordHammockDiagram.ThmA.WContr (EnrichedCategory.Hom (V := SSet.{u})
      (StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction.Rig.mk (r0 n) : StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction.Rig (RC.{u} n))
      (StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction.Rig.mk (r1 n)) : SSet.{u}) :=
  wcontr_of_iso (rconeIso n) (spU_wcontr n)

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
