module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.ULift
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanComplexUniverseLift StableAdams.ArithmeticFractureSquare.Coherent
open SSet SSet.modelCategoryQuillen

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

private theorem dnS_postcomp {X Y : SSet.{0}} (p : X ⟶ Y) {n : SimplexCategory}
    (g : (SSet.stdSimplex.{1}.obj n) ⟶ SSet.uliftFunctor.{1, 0}.obj X) :
    dnS.{0, 1} (g ≫ SSet.uliftFunctor.{1, 0}.map p) = dnS.{0, 1} g ≫ p := by
  apply SSet.yonedaEquiv.injective
  simp only [dnS, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

private theorem yoneda_upS {X : SSet.{0}} {n : SimplexCategory}
    (g : (SSet.stdSimplex.{0}.obj n) ⟶ X) :
    SSet.yonedaEquiv (upS.{0, 1} g) = ULift.up (SSet.yonedaEquiv g) :=
  Equiv.apply_symm_apply _ _

private theorem upS_postcomp {X Y : SSet.{0}} (p : X ⟶ Y) {n : SimplexCategory}
    (g : (SSet.stdSimplex.{0}.obj n) ⟶ X) :
    upS.{0, 1} (g ≫ p) = upS.{0, 1} g ≫ SSet.uliftFunctor.{1, 0}.map p := by
  apply SSet.yonedaEquiv.injective
  simp only [yoneda_upS, SSet.yonedaEquiv_comp]
  rfl

theorem ulift_kan_fibration {X Y : SSet.{0}} (p : X ⟶ Y) (hp : J.rlp p) :
    J.rlp (SSet.uliftFunctor.{1, 0}.map p) := by
  let _ : Fibration p := (SSet.modelCategoryQuillen.fibration_iff p).2 hp
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  constructor
  intro t b sq
  let p' := SSet.uliftFunctor.{1, 0}.map p
  let bd := fun (j : Fin (n + 2)) (hj : j ≠ i) => SSet.horn.ι i j hj ≫ t
  have hbd : SSet.horn.IsCompatible bd := SSet.horn.IsCompatible.of_hom t
  have hbd' : SSet.horn.IsCompatible (i := i) (fun j hj => dnS.{0, 1} (bd j hj)) := by
    obtain _ | n := n
    · trivial
    · intro j k hj hk hjk
      have h := hbd j k hj hk hjk
      change SSet.stdSimplex.map _ ≫ dnS.{0, 1} (bd j hj) =
        SSet.stdSimplex.map _ ≫ dnS.{0, 1} (bd k hk)
      rw [← dnS_comp, ← dnS_comp]
      exact congrArg (dnS.{0, 1}) h
  have hc (j : Fin (n + 2)) (hj : j ≠ i) :
      dnS.{0, 1} (bd j hj) ≫ p = SSet.stdSimplex.δ j ≫ dnS.{0, 1} b := by
    have hjw : bd j hj ≫ p' = SSet.stdSimplex.δ j ≫ b := by
      change (SSet.horn.ι i j hj ≫ t) ≫ p' = _
      rw [Category.assoc, sq.w, ← Category.assoc, SSet.horn.ι_ι]
    exact (dnS_postcomp p (bd j hj)).symm.trans
      ((congrArg (dnS.{0, 1}) hjw).trans (dnS_comp _ b))
  obtain ⟨g, hg, hgp⟩ := hbd'.exists_lift p (dnS.{0, 1} b) hc
  refine ⟨⟨{ l := upS.{0, 1} g, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply SSet.horn.hom_ext'
    intro j hj
    rw [SSet.horn.ι_ι_assoc]
    change SSet.stdSimplex.map _ ≫ upS.{0, 1} g = bd j hj
    rw [← upS_comp]
    change upS.{0, 1} (SSet.stdSimplex.δ j ≫ g) = bd j hj
    rw [hg j hj, upS_dnS]
  · exact (upS_postcomp p g).symm.trans ((congrArg (upS.{0, 1}) hgp).trans (upS_dnS b))

theorem spectrumUL_levelFibration {E F : Spectrum.{0}} (p : E ⟶ F)
    (hp : Spectrum.IsLevelFibration p) : Spectrum.IsLevelFibration (spectrumUL.map p) := by
  intro n
  change J.rlp (SSet.uliftFunctor.{1, 0}.map (PtSSet.toSSet.map (p.f n)))
  exact ulift_kan_fibration _ (hp n)

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
