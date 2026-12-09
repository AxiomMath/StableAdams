module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.IndexEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Opposite
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Opposite invariance of nerve weak equivalences and the costructured Theorem A

For small categories `C, D : Type u` and a functor `F : C ⥤ D`:

* `bmap_weak_iff`: for any map `φ` of simplicial sets, `𝖻(Δᵒᵖ, φ)` is weak iff `φ` is (the
  universe-general evaluation `SkeletalCoendPresentation.IndexBarU.ev` is weak and natural);
* **`nerveMap_op_weak_iff`**: `N(Fᵒᵖ)` is weak iff `N F` is, through the natural zigzag
  `N A ← 𝖻(Δᵒᵖ, N A) ≅ 𝖻(Δᵒᵖ, N Aᵒᵖ) → N Aᵒᵖ` of `SkeletalCoendPresentation.OpNerveU`;
* `wcontr_nerve_op_iff`: `N Cᵒᵖ` is weakly contractible iff `N C` is;
* **`theoremA_co`** (Theorem A, costructured form): if every `N(Φ ↓ q)`
  (`CostructuredArrow Φ q`) is weakly contractible, then `N Φ` is weak. This is
  `SignedWordHammockDiagram.ThmA.theoremA` for `Φᵒᵖ`, with `costructuredArrowOpEquivalence`.
-/

open CategoryTheory Opposite Simplicial

namespace StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA (WContr toPt wcontr_of_weak theoremA)
open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.IndexBarU (B Bmap ev ev_weak ev_naturality)
open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.OpNerveU (revMap revIso revMap_naturality)

lemma weak_iff_of_weak_source {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    WContr X ↔ WContr Y := by
  constructor
  · intro hX
    have e : toPt X = f ≫ toPt Y := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    unfold WContr at hX ⊢
    rw [e] at hX
    exact SSetW.IsWeakEquivalence.of_comp_right hf hX
  · exact wcontr_of_weak f hf

/-- `𝖻(Δᵒᵖ, φ)` is weak iff `φ` is. -/
theorem bmap_weak_iff {L L' : SSet.{u}} (φ : L ⟶ L') :
    SSetW.IsWeakEquivalence (Bmap φ) ↔ SSetW.IsWeakEquivalence φ := by
  have e := ev_naturality φ
  constructor
  · intro h
    have h2 : SSetW.IsWeakEquivalence (ev L ≫ φ) := by
      rw [← e]; exact h.comp (ev_weak L')
    exact SSetW.IsWeakEquivalence.of_comp_right (ev_weak L) h2
  · intro h
    have h2 : SSetW.IsWeakEquivalence (Bmap φ ≫ ev L') := by
      rw [e]; exact (ev_weak L).comp h
    exact SSetW.IsWeakEquivalence.of_comp_left (ev_weak L') h2

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- **`N(Fᵒᵖ)` is weak iff `N F` is.** -/
theorem nerveMap_op_weak_iff (F : C ⥤ D) :
    SSetW.IsWeakEquivalence (nerveMap F.op) ↔ SSetW.IsWeakEquivalence (nerveMap F) := by
  rw [← bmap_weak_iff (nerveMap F.op), ← bmap_weak_iff (nerveMap F)]
  have e := revMap_naturality F
  have hC : SSetW.IsWeakEquivalence (revMap C) :=
    @SSetW.isWeakEquivalence_of_isIso _ _ _ (revIso C).isIso_hom
  have hD : SSetW.IsWeakEquivalence (revMap D) :=
    @SSetW.isWeakEquivalence_of_isIso _ _ _ (revIso D).isIso_hom
  constructor
  · intro h
    have h2 : SSetW.IsWeakEquivalence (Bmap (nerveMap F) ≫ revMap D) := by
      rw [e]; exact hC.comp h
    exact SSetW.IsWeakEquivalence.of_comp_left hD h2
  · intro h
    have h2 : SSetW.IsWeakEquivalence (revMap C ≫ Bmap (nerveMap F.op)) := by
      rw [← e]; exact h.comp hD
    exact SSetW.IsWeakEquivalence.of_comp_right hC h2

/-- `N Cᵒᵖ` and `N C` are weakly equivalent (through `𝖻(Δᵒᵖ, -)`): one is weakly contractible iff
the other is. -/
theorem wcontr_nerve_op_iff : WContr (nerve Cᵒᵖ) ↔ WContr (nerve C) := by
  rw [← weak_iff_of_weak_source _ (ev_weak (nerve C)),
    ← weak_iff_of_weak_source _ (ev_weak (nerve Cᵒᵖ))]
  exact (weak_iff_of_weak_source _
    (@SSetW.isWeakEquivalence_of_isIso _ _ _ (revIso C).isIso_hom)).symm

/-- **Theorem A, costructured form**: if every `N(Φ ↓ q)` is weakly contractible, then
`N Φ` is a weak equivalence. -/
theorem theoremA_co (Φ : C ⥤ D) (h : ∀ q : D, WContr (nerve (CostructuredArrow Φ q))) :
    SSetW.IsWeakEquivalence (nerveMap Φ) := by
  rw [← nerveMap_op_weak_iff]
  refine theoremA Φ.op fun q => ?_
  have e := costructuredArrowOpEquivalence Φ q.unop
  exact SignedWordHammockDiagram.ThmA.wcontr_of_equivalence e.symm (wcontr_nerve_op_iff.2 (h q.unop))

end StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction
