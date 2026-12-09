module

public import StableAdams.AlgebraicTopology.Picard.Even.HomotopyPullback
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.ZeroSpacePiOne
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.PicardFundamentalGroup
open scoped unitInterval Topology.Homotopy

noncomputable section
universe u v

namespace StableAdams.EvenPicardSpectrum

theorem fundamentalMap_bijective {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (a : X)
    (h : Function.Bijective (homotopyGroupMap (Fin 1) g a)) :
    Function.Bijective (FundamentalGroup.map g a) := by
  let e₁ := HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := a)
  let e₂ := HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := g a)
  have he : e₂ ∘ homotopyGroupMap (Fin 1) g a = FundamentalGroup.map g a ∘ e₁ := by
    funext z
    induction z using Quotient.inductionOn
    rfl
  have hb := e₂.bijective.comp h
  rw [he] at hb
  exact (Function.Bijective.of_comp_iff _ e₁.bijective).1 hb

theorem fundamentalMapOfEq_bijective {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) {a : X} {b : Y} (h : g a = b)
    (hb : Function.Bijective (homotopyGroupMap (Fin 1) g a)) :
    Function.Bijective (FundamentalGroup.mapOfEq g h) := by
  unfold FundamentalGroup.mapOfEq
  rw [MonoidHom.coe_comp]
  exact (MulEquiv.bijective _).comp (fundamentalMap_bijective g a hb)

variable (p : ℕ) [Fact p.Prime]

abbrev evenPicardSpace : SSet.{1} := toSSet.obj (((evenPicard p : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{1}) : Spectrum.{1}).E 0)
abbrev picardZero : SSet.{1} :=
  toSSet.obj ((StableAdams.PicardGammaSpace.PicardSpectrum.spectrum (presentation p) (monoidalPresentation p)).E 0)
abbrev projectionZero : evenPicardSpace p ⟶ picardZero p := toSSet.map ((evenProjection p).f 0)

theorem projectionZero_piOne (x : SSet.toTop.obj (evenPicardSpace p)) :
    Function.Bijective (homotopyGroupMap (Fin 1) (SSet.toTop.map (projectionZero p)).hom x) :=
  zeroSpace_piOne_bijective (evenPicard_kanOmega p).1
    (StableAdams.PicardGammaSpace.PicardSpectrum.spectrum_omega (presentation p) (monoidalPresentation p))
    (evenProjection p) (evenProjection_positive p 1 le_rfl) x

def projectionVertexEquiv (x : (evenPicardSpace p) _⦋0⦌) :
    FundamentalGroup (SSet.toTop.obj (evenPicardSpace p)) (vertex x) ≃*
      FundamentalGroup (SSet.toTop.obj (picardZero p)) (vertex ((projectionZero p).app _ x)) :=
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq (SSet.toTop.map (projectionZero p)).hom
    (vertex_app (projectionZero p) x))
    (fundamentalMapOfEq_bijective _ (vertex_app (projectionZero p) x) (projectionZero_piOne p (vertex x)))

theorem projectionVertexEquiv_apply (x : (evenPicardSpace p) _⦋0⦌)
    (a : FundamentalGroup (SSet.toTop.obj (evenPicardSpace p)) (vertex x)) :
    projectionVertexEquiv p x a = FundamentalGroup.mapOfEq (SSet.toTop.map (projectionZero p)).hom
      (vertex_app (projectionZero p) x) a := rfl

theorem projectionVertexEquiv_positive_edge (x : (evenPicardSpace p) _⦋0⦌)
    (s : (StableAdams.SectionedFibrationClassification.Core.LMap x x) _⦋0⦌) :
    projectionVertexEquiv p x (edgeLoop x s) =
      edgeLoop ((projectionZero p).app _ x) (pushLoop (projectionZero p) x s) :=
  edgeLoop_natural (projectionZero p) x s

end StableAdams.EvenPicardSpectrum
