module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.CofibrantReplacement
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Spectrum
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SequentialDerivedCoequalizer
open WalkingParallelPair WalkingParallelPairHom StableAdams.ArithmeticFractureSquare.ParallelPairModel
noncomputable section
universe u
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

private abbrev constantPoint (X : Pointed.{u}) : X ⟶ X := ⟨fun _ => X.point, rfl⟩

private theorem disjoint_of_degree_coprod {X Y : Pointed.{u}} (a b : X ⟶ Y)
    (hl : Function.Injective (coprod.desc a b).toFun) : PairImagesDisjoint a b := by
  let i : X ⟶ X ⨿ X := coprod.inl
  let j : X ⟶ X ⨿ X := coprod.inr
  let r := coprod.desc (𝟙 X) (constantPoint X)
  let s := coprod.desc (constantPoint X) (𝟙 X)
  have applyEq {e : X ⟶ X ⨿ X} {w : X ⨿ X ⟶ X} {z : X ⟶ X} (h : e ≫ w = z) (x : X) :
      w.toFun (e.toFun x) = z.toFun x := congrFun (congrArg Pointed.Hom.toFun h) x
  have h := pairImagesDisjoint_of_latch i j (coprod.desc a b) r s
    (applyEq (coprod.inl_desc _ _)) (applyEq (coprod.inr_desc _ _))
    (applyEq (coprod.inr_desc _ _)) (applyEq (coprod.inl_desc _ _)) hl
  simpa only [i, j, coprod.inl_desc, coprod.inr_desc] using h

variable (X : WalkingParallelPair ⥤ Stable.{u}) (k : ℕ) (n : SimplexCategoryᵒᵖ)

theorem pairImagesDisjoint_of_pairArrow_mono [Mono (PtSSet.toSSet.map ((pairArrow X).f k))] :
    PairImagesDisjoint (((X.map left).f k).app n) (((X.map right).f k).app n) := by
  let D := spectrumDegreeEvaluation k n
  let O : Spectrum.{u} := X.obj zero
  let l := D.map (pairArrow X)
  have hl : Function.Injective l.toFun :=
    (PtSSet.mono_iff_injective ((pairArrow X).f k)).1
      ((DegreewiseHammockComparison.StrictDet.mono_toSSet_iff ((pairArrow X).f k)).1 inferInstance) n
  let c := coprodComparison D O O
  have hc : Function.Injective c.toFun := by
    intro x y h
    have e := congrArg (inv c).toFun h
    have w (z) : (inv c).toFun (c.toFun z) = z :=
      congrFun (congrArg Pointed.Hom.toFun (IsIso.hom_inv_id c)) z
    simpa only [w] using e
  have h : coprod.desc (D.map (X.map left)) (D.map (X.map right)) = c ≫ l := by
    apply coprod.hom_ext
    · erw [coprod.inl_desc, ← Category.assoc, coprodComparison_inl, ← D.map_comp, coprod.inl_desc]
    · erw [coprod.inr_desc, ← Category.assoc, coprodComparison_inr, ← D.map_comp, coprod.inr_desc]
  apply disjoint_of_degree_coprod
  change Function.Injective (coprod.desc (D.map (X.map left)) (D.map (X.map right))).toFun
  rw [h]
  exact hl.comp hc

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
