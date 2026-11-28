module

public import StableAdams.AlgebraicTopology.Picard.GammaSpace.Normalization
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SkeletonComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Picard.GammaSpace.ComponentFunctor
import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CoreProduct
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.GammaSpaceHomotopyTheory.PiZeroPow

namespace StableAdams.PicardGammaSpace.PicardGamma

noncomputable section
universe u

theorem emptyPower_toPt_iso (K : SSet.{u}) :
    IsIso (SignedWordHammockDiagram.ThmA.toPt (SSetPow K 0)) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro U
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro a b _
    funext i
    exact Fin.elim0 i
  · intro y
    exact ⟨Fin.elim0, StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.Collapse.d0_eq _ _⟩

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hp : leftFibrations p)
  (hm : CoCart.IsSymMonPresentation p)

def diagram : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u} :=
  StableAdams.SectionedFibrationClassification.finPtOfGamma ⋙
    (AsSmall.up : StableAdams.SectionedFibrationClassification.FinPt ⥤ CoCart.FinS.{u}) ⋙ CommaRect.LBFunctor p

include hm in
theorem fibre_zero_contr :
    SignedWordHammockDiagram.ThmA.WContr (CoCart.fib p (CoCart.vtx 0) : SSet.{u}) := by
  let := hm.1.1
  let : (CoCart.fib p (CoCart.vtx 0) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 0)
  let : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  let := CoreProducts.pi_quasicategory (fun _ : Fin 0 =>
    (CoCart.fib p (CoCart.vtx 1) : SSet.{u}))
  obtain ⟨T, hT⟩ := hm.2 0
  let e := ComponentSegal.powerIso (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) 0
  let := emptyPower_toPt_iso (CoCart.fib p (CoCart.vtx 1) : SSet.{u})
  have h := ((ComponentSegal.catEquiv_weak (Pi.lift T.t) hT).comp
    (SSetW.isWeakEquivalence_of_isIso e.hom)).comp
      (SSetW.isWeakEquivalence_of_isIso (SignedWordHammockDiagram.ThmA.toPt
        (SSetPow (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) 0)))
  have he : Pi.lift T.t ≫ e.hom ≫ SignedWordHammockDiagram.ThmA.toPt _ =
      SignedWordHammockDiagram.ThmA.toPt (CoCart.fib p (CoCart.vtx 0) : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold SignedWordHammockDiagram.ThmA.WContr
  simpa only [Category.assoc, he] using h

include hp hm in
theorem diagram_zero_contr :
    SignedWordHammockDiagram.ThmA.WContr ((diagram p).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)) := by
  have h0 := fibre_zero_contr p hm
  unfold SignedWordHammockDiagram.ThmA.WContr at h0 ⊢
  have he : (ComponentSegal.fibreIso p 0).inv ≫
      SignedWordHammockDiagram.ThmA.toPt (CoCart.fib p (CoCart.vtx 0) : SSet.{u}) =
      SignedWordHammockDiagram.ThmA.toPt (CommaRect.Eb p (CoCart.pt 0) : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hf := (SSetW.isWeakEquivalence_of_isIso (ComponentSegal.fibreIso p 0).inv).comp h0
  rw [he] at hf
  have hi : CommaRect.incl p (CoCart.pt 0) ≫ SignedWordHammockDiagram.ThmA.toPt (CommaRect.LB p (CoCart.pt 0)) =
      SignedWordHammockDiagram.ThmA.toPt (CommaRect.Eb p (CoCart.pt 0) : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact SSetW.IsWeakEquivalence.of_comp_right (CommaRect.incl_weak p (CoCart.pt 0) hp)
    (hi.symm ▸ hf)

def gamma : GammaSpace.{u} := GammaNormalize.normalize (diagram p)

include hp hm in
theorem quotient_weak (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    SSetW.IsWeakEquivalence ((GammaNormalize.quotientMap (diagram p)).app n) :=
  GammaNormalize.quotientMap_weak (diagram p) (diagram_zero_contr p hp hm) n

end
end StableAdams.PicardGammaSpace.PicardGamma
