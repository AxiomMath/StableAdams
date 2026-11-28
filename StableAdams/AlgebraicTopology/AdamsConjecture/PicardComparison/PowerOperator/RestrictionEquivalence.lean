module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.ZeroSphere
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem cotensorRestriction_unit_eq {m n : SimplexCategory} (α : m ⟶ n) :
    cotensorRestriction (SSet.stdSimplex.{0}.map α) ptS0 =
      (unitCotensorIso n.len).hom ≫ (unitCotensorIso m.len).inv := by
  obtain ⟨m⟩ := m
  obtain ⟨n⟩ := n
  apply NatTrans.ext
  funext U
  apply Pointed.Hom.ext
  funext F
  apply MapFam.ext
  funext V β
  apply Pointed.Hom.ext
  funext t
  cases t with
  | none => exact (F.app V β).map_point
  | some t =>
    let β' := SSet.stdSimplex.objEquiv.{0} t ≫ α
    have h := (unitFamilyValue_constant F β β').trans
      (unitFamilyValue_constant F (𝟙 U.unop) (SimplexCategory.const U.unop ⦋n⦌ 0)).symm
    change (F.app V β).toFun (some ((SSet.stdSimplex.map α).app V t)) =
      unitFamilyValue F (𝟙 U.unop) (SimplexCategory.const U.unop ⦋n⦌ 0)
    have ht : (SSet.stdSimplex.map α).app V t = SSet.stdSimplex.objEquiv.{0}.symm β' := by
      rw [SSet.stdSimplex.objEquiv_symm_comp, SSet.stdSimplex.objEquiv.symm_apply_apply]
    rw [ht]
    exact h

theorem cofibrantNativeRestriction_WCW (p : ℕ) {m n : SimplexCategory}
    (α : m ⟶ n) (Y : PtSSet.{0}) (k : ℕ) :
    WCW (WJp p) (asCofSpectrumMap
      (cotensorRestriction (SSet.stdSimplex.{0}.map α) (maySingularPower Y k))) := by
  cases k with
  | zero =>
    change WCW (WJp p) (asCofSpectrumMap (cotensorRestriction (SSet.stdSimplex.map α) ptS0))
    rw [cotensorRestriction_unit_eq]
    apply WCW_iso
    unfold asCofSpectrumMap
    infer_instance
  | succ k =>
    change WCW (WJp p) (asCofSpectrumMap
      (cotensorRestriction (SSet.stdSimplex.map α) (PtTop.sing (mayRealPower Y (k + 1)))))
    let : SSet.KanComplex (toSSet.obj (PtTop.sing (mayRealPower Y (k + 1)))) :=
      singularComplex_kanComplex _
    exact cofibrantCotensorRestriction_WCW p α _

theorem orderedNativeRestriction_WCW (p : ℕ) {m n : SimplexCategory} (α : m ⟶ n)
    (Y : PtSSet.{0}) (is : List ℕ) :
    WCW (WJp p) (orderedCofibrantRestriction (SSet.stdSimplex.{0}.map α)
      (is.map (maySingularPower Y))) := by
  induction is with
  | nil =>
    change WCW (WJp p) (𝟙 _)
    exact WCW_iso _ _ (by infer_instance)
  | cons i is hi =>
    exact WCW_tensor _ _ _ (cofibrantNativeRestriction_WCW p α Y i) hi

end StableAdams.EvenPicardSpectrum.MayRectification
