module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.LevelZeroLifts
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RealizedHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.Circle.TwoEdgeRealizationPaths
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized product coordinates for the κ cylinder legs

The archived interval coordinate `StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo` (used by `spectrumCylinder`) is matched
with the existing `productHomeo_symm_endPt` at the named endpoints, and the product coordinates are
natural in the first factor. Source only; not elaborated. Provenance: fracture-adams κ r956.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex
open scoped unitInterval
noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

universe u

/-- The archived parameter of the named endpoint `e`. -/
def endParam (e : Fin 2) : I := if e = 0 then 0 else 1

theorem vtx_eq_obj₀Equiv_symm (e : Fin 2) :
    (StableAdams.SectionedFibrationClassification.MapInv.vtx e : (Δ[1] : SSet.{u}) _⦋0⦌) = SSet.stdSimplex.obj₀Equiv.symm e := by
  apply SSet.stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem endPt_eq_intervalHomeo (e : Fin 2) :
    KanQuillen.endPt.{u} e = StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo.{u} (endParam e) := by
  rw [endParam, StableAdams.TwoEdgeCircle.interval_endpoint]
  have h0 : stdSimplexHomeo 0 (default : stdSimplex ℝ (Fin 1)) =
      simplex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌) default := by
    rw [simplex_stdSimplex, Equiv.apply_symm_apply]
    exact congrArg (stdSimplexHomeo 0) (stdSimplex.map_id_apply _).symm
  unfold KanQuillen.endPt
  rw [h0, simplex_naturality]
  refine congrArg (fun s => simplex s (default : stdSimplex ℝ (Fin 1))) ?_
  apply SSet.stdSimplex.obj₀Equiv.injective
  rfl

theorem productHomeo_symm_endParam (L : SSet.{u}) (e : Fin 2) (z : SSet.toTop.obj L) :
    (productHomeoOfCompact L Δ[1]).symm (z, StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo (endParam e)) =
      SSet.toTop.map (endIncl L e) z := by
  rw [← endPt_eq_intervalHomeo, StableAdams.ArithmeticFractureSquare.SingRealHomotopy.productHomeo_symm_endPt]
  simp only [endIncl, vtx_eq_obj₀Equiv_symm]

theorem productHomeo_apply (K : SSet.{u}) (w : SSet.toTop.obj (K ⊗ Δ[1])) :
    productHomeoOfCompact K Δ[1] w =
      (SSet.toTop.map (fst K Δ[1]) w, SSet.toTop.map (snd K Δ[1]) w) := by
  change coordEquiv K Δ[1] w = _
  rw [coordEquiv_apply]
  rfl

theorem productHomeo_apply_symm (K : SSet.{u}) (z : SSet.toTop.obj K)
    (s : SSet.toTop.obj (Δ[1] : SSet.{u})) :
    SSet.toTop.map (fst K Δ[1]) ((productHomeoOfCompact K Δ[1]).symm (z, s)) = z ∧
      SSet.toTop.map (snd K Δ[1]) ((productHomeoOfCompact K Δ[1]).symm (z, s)) = s := by
  have h := productHomeo_apply K ((productHomeoOfCompact K Δ[1]).symm (z, s))
  rw [Homeomorph.apply_symm_apply] at h
  exact ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩

/-- Naturality of the realized product coordinates in the first factor. -/
theorem productHomeo_symm_whisker {L K : SSet.{u}} (j : L ⟶ K) (z : SSet.toTop.obj L)
    (s : SSet.toTop.obj (Δ[1] : SSet.{u})) :
    SSet.toTop.map (j ▷ Δ[1]) ((productHomeoOfCompact L Δ[1]).symm (z, s)) =
      (productHomeoOfCompact K Δ[1]).symm (SSet.toTop.map j z, s) := by
  rw [Homeomorph.eq_symm_apply, productHomeo_apply]
  obtain ⟨h1, h2⟩ := productHomeo_apply_symm L z s
  refine Prod.ext ?_ ?_
  · change (SSet.toTop.map (j ▷ Δ[1]) ≫ SSet.toTop.map (fst K Δ[1])) _ = _
    rw [← Functor.map_comp, whiskerRight_fst, Functor.map_comp, ConcreteCategory.comp_apply, h1]
  · change (SSet.toTop.map (j ▷ Δ[1]) ≫ SSet.toTop.map (snd K Δ[1])) _ = _
    rw [← Functor.map_comp, whiskerRight_snd, h2]

variable {L K Y : SSet.{u}}

/-- The realized interval leg of a simplicial homotopy in the archived coordinate, parameter first. -/
def realLeg (G : L ⊗ Δ[1] ⟶ Y) : C(I × SSet.toTop.obj L, SSet.toTop.obj Y) :=
  ⟨fun z => SSet.toTop.map G
      ((productHomeoOfCompact L Δ[1]).symm (z.2, StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo z.1)),
    (SSet.toTop.map G).hom.continuous.comp
      ((productHomeoOfCompact L Δ[1]).symm.continuous.comp
        (continuous_snd.prodMk (StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo.continuous.comp continuous_fst)))⟩

theorem realLeg_end (G : L ⊗ Δ[1] ⟶ Y) (e : Fin 2) (z : SSet.toTop.obj L) :
    realLeg G (endParam e, z) = SSet.toTop.map (endIncl L e ≫ G) z := by
  change SSet.toTop.map G ((productHomeoOfCompact L Δ[1]).symm
    (z, StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo (endParam e))) = _
  rw [productHomeo_symm_endParam, Functor.map_comp, ConcreteCategory.comp_apply]

theorem realLeg_whisker (j : L ⟶ K) (G : K ⊗ Δ[1] ⟶ Y) (z : I × SSet.toTop.obj L) :
    realLeg ((j ▷ Δ[1]) ≫ G) z = realLeg G (z.1, SSet.toTop.map j z.2) := by
  change SSet.toTop.map ((j ▷ Δ[1]) ≫ G) _ = SSet.toTop.map G _
  rw [Functor.map_comp, ConcreteCategory.comp_apply, productHomeo_symm_whisker]

theorem realLeg_fst (j : L ⟶ Y) (z : I × SSet.toTop.obj L) :
    realLeg (fst L Δ[1] ≫ j) z = SSet.toTop.map j z.2 := by
  change SSet.toTop.map (fst L Δ[1] ≫ j) _ = _
  rw [Functor.map_comp, ConcreteCategory.comp_apply,
    (productHomeo_apply_symm L z.2 (StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo z.1)).1]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa
