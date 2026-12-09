module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.RealizationComparison
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LoopMap
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelTriangle
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.SectionedFibrationClassification StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.EtaleHomotopyType.Realization StableAdams.ArithmeticFractureSquare.SingRealHomotopy

noncomputable section
namespace StableAdams.EvenPicardSpectrum
variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev M := SM X k
private abbrev B := (selfEqRankMonoidAction X k).actionCat.singNerve
private abbrev v (g : M X k) :=
  (TopCat.toSSetObjEquiv (TopCat.of (M X k)) (op ⦋0⦌)).symm (ContinuousMap.const _ g)
private abbrev loop (g : M X k) := selfEqRankMonoidRealLoop X k (vertex (v X k g))

theorem selfEqRankMonoidRealLoop_labelProduct (f g : M X k) :
    ((loop X k f).trans (loop X k g)).Homotopic (loop X k (f*g)) := by
  let T := SSet.yonedaEquiv.symm (selfEqRankMonoidLabelTriangle X k f g)
  let F : C(Convexity.StdSimplex ℝ (Fin 3), |B X k|) := (rz T).comp ⟨⦋2⦌.toTopHomeo.symm, ⦋2⦌.toTopHomeo.symm.continuous⟩
  have edge (i : Fin 3) (h : M X k) (e : (B X k).δ i (selfEqRankMonoidLabelTriangle X k f g) =
      SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k h)) (t : unitInterval) :
      loop X k h t = F (Convexity.StdSimplex.map i.succAbove (φ t)) := by
    have he : SSet.stdSimplex.δ i ≫ T = selfEqRankMonoidLabelEdge X k h := by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.stdSimplex.yonedaEquiv_δ_comp, T, Equiv.apply_symm_apply] using e
    rw [selfEqRankMonoidRealLoop_label, ← he, ← rz_comp_apply]
    apply congrArg (rz T)
    apply ⦋2⦌.toTopHomeo.injective
    change _ = ⦋2⦌.toTopHomeo (⦋2⦌.toTopHomeo.symm _)
    rw [Homeomorph.apply_symm_apply]
    refine (SimplexCategory.toTopHomeo_naturality_apply (SimplexCategory.δ i) (intervalHomeo t)).trans ?_
    apply congrArg (Convexity.StdSimplex.map i.succAbove)
    apply Convexity.StdSimplex.homeomorphI.injective
    change TopCat.I.homeomorph (SSet.stdSimplex.toTopObjIsoI.hom (SSet.stdSimplex.toTopObjIsoI.inv (TopCat.I.homeomorph.symm t))) = _
    rw [CategoryTheory.Iso.inv_hom_id_apply, Homeomorph.apply_symm_apply, φ, Homeomorph.apply_symm_apply]
  obtain ⟨h₂,h₁,h₀⟩ := selfEqRankMonoidLabelTriangle_faces X k f g
  let a := facePath 2 (a := 0) (b := 1) rfl rfl
  let b := facePath 0 (a := 1) (b := 2) rfl rfl
  let c := facePath 1 (a := 0) (b := 2) rfl rfl
  have v₀ := ((loop X k f).source).symm.trans ((edge 2 f h₂ 0).trans (congrArg F a.source))
  have v₁ := ((loop X k f).target).symm.trans ((edge 2 f h₂ 1).trans (congrArg F a.target))
  have v₂ := ((loop X k g).target).symm.trans ((edge 0 g h₀ 1).trans (congrArg F b.target))
  have ea : loop X k f = (a.map F.continuous).cast v₀ v₁ := Path.ext (funext (edge 2 f h₂))
  have eb : loop X k g = (b.map F.continuous).cast v₁ v₂ := Path.ext (funext (edge 0 g h₀))
  have ec : loop X k (f*g) = (c.map F.continuous).cast v₀ v₂ := Path.ext (funext (edge 1 _ h₁))
  rw [ea, eb, ec]
  apply homotopic_cast
  have H := (SimplyConnectedSpace.paths_homotopic (a.trans b) c).map F
  rw [Path.map_trans] at H
  exact H

end StableAdams.EvenPicardSpectrum
