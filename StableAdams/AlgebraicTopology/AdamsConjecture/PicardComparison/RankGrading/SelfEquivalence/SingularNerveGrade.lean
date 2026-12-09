module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeDecomposition
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.NatGrade
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})
private abbrev D := selfEqDiscreteFixedSmash X
private abbrev P := (D X).toKPermCat
private abbrev C := (P X).toKArrowCat

/-- Strings of self-equivalences of rank k in the unary singular nerve. -/
def selfEqUnaryGrade (k : ℕ) : (C X).singNerve.Subcomplex where
  obj _ := { s | gRank (C := C X) (D X).grade s = k }
  map f s hs := (gRank_map (C := C X) (ρ := (D X).grade)
    ((continuous_sigma_iff.2 fun _ => continuous_const :
      Continuous (Sigma.fst : (Σ i, (D X).V i) → ℕ)).comp (D X).obEquiv.continuous)
    (grade_src_eq_tgt (D X)) f s).trans hs

private theorem epsRank {K : SimplexCategoryᵒᵖ} (s : (mayCatAt (D X) 1).singNerve.obj K) :
    gRank (C := C X) (D X).grade ((epsOne (P X)).singNerveMap.app K s) =
      simplexRank (D X) s oneS :=
  gRank_singNerveMap (C := mayCatAt (D X) 1) (continuous_rank (P := D X)) (rank_arr (D X) 1)
    (epsOne (P X)) (D X).grade (fun r => r oneS) (fun _ => rfl) s

private theorem grade_iff {K : SimplexCategoryᵒᵖ} (s : (mayCatAt (D X) 1).singNerve.obj K) (k : ℕ) :
    (BGX X).G.grade 1 K s = (unaryNatGrade k).down ↔ simplexRank (D X) s oneS = k := by
  have e := extGrade_coe (simplexRank (D X) s) oneS
  constructor
  · intro h
    exact e.symm.trans (congrArg (fun v : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1 => v.val 1) h)
  · intro h
    apply congrArg ULift.down
    apply unaryNatGrade.symm.injective (a₁ := ⟨_⟩) (a₂ := unaryNatGrade k)
    exact e.trans h

private theorem invHom {A B : SSet.{1}} (e : A ≅ B) (K : SimplexCategoryᵒᵖ) (x : B.obj K) :
    e.hom.app K (e.inv.app K x) = x :=
  ConcreteCategory.congr_hom (Iso.inv_hom_id_app e K) x

private theorem homInv {A B : SSet.{1}} (e : A ≅ B) (K : SimplexCategoryᵒᵖ) (x : A.obj K) :
    e.inv.app K (e.hom.app K x) = x :=
  ConcreteCategory.congr_hom (Iso.hom_inv_id_app e K) x

private theorem epsMem (k : ℕ) {K : SimplexCategoryᵒᵖ}
    (s : (mayZeroSectionGammaGradeFamily X (unaryNatGrade k)).obj K) :
    (epsOne (P X)).singNerveMap.app K s.val ∈ (selfEqUnaryGrade X k).obj K :=
  (epsRank X s.val).trans ((grade_iff X s.val k).1 s.property)

private theorem sigMem (k : ℕ) {K : SimplexCategoryᵒᵖ}
    (s : (selfEqUnaryGrade X k).toSSet.obj K) :
    (BGX X).G.grade 1 K ((sigOne (P X)).singNerveMap.app K s.val) = (unaryNatGrade k).down := by
  apply (grade_iff X _ k).2
  refine (epsRank X _).symm.trans ?_
  have h : (epsOne (P X)).singNerveMap.app K ((sigOne (P X)).singNerveMap.app K s.val) = s.val :=
    invHom (oneSingIso (P X)) K s.val
  exact (congrArg (gRank (C := C X) (D X).grade) h).trans s.property

private def unaryGradeEquiv (k : ℕ) (K : SimplexCategoryᵒᵖ) :
    (mayZeroSectionGammaGradeFamily X (unaryNatGrade k)).obj K ≃ (selfEqUnaryGrade X k).toSSet.obj K where
  toFun s := ⟨(epsOne (P X)).singNerveMap.app K s.val, epsMem X k s⟩
  invFun s := ⟨(sigOne (P X)).singNerveMap.app K s.val, sigMem X k s⟩
  left_inv s := Subtype.ext (homInv (oneSingIso (P X)) K s.val)
  right_inv s := Subtype.ext (invHom (oneSingIso (P X)) K s.val)

/-- The literal grade is the rank-k subcomplex of the singular self-equivalence nerve. -/
def mayZeroSectionGammaGradeUnaryIso (k : ℕ) :
    mayZeroSectionGammaGradeFamily X (unaryNatGrade k) ≅ (selfEqUnaryGrade X k).toSSet :=
  NatIso.ofComponents (F := mayZeroSectionGammaGradeFamily X (unaryNatGrade k))
    (G := (selfEqUnaryGrade X k).toSSet) (fun K => (unaryGradeEquiv X k K).toIso)
    (fun f => ConcreteCategory.hom_ext _ _ fun s =>
      Subtype.ext (ConcreteCategory.congr_hom ((epsOne (P X)).singNerveMap.naturality f) s.val))

end StableAdams.EvenPicardSpectrum
