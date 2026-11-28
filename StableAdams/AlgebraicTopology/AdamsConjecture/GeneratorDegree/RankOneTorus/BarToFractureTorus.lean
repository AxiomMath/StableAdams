module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarFiberSimplyConnected
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.DiagramPostcomposition

@[expose] public section

open CategoryTheory Limits Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten
open StableAdams.SectionedSmashFibration StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option quotPrecheck false

open private a b f fibre from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private fibreAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private unaryReal unaryAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "α" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "grade" => RankOneFractureZero.rankOne
local notation "R" => RF.obj Bpre
local notation "Sg" => SSet.toTop ⋙ TopCat.toSSet

private abbrev frameSource : Sectioned X := ⟨R, hR⟩
private abbrev shift : frameSource p q hpq ⟶ frameSource p q hpq :=
  StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence (RF.map α) hA

private theorem correctedBarShift :
    fibreAdams p q hpq ≫ (placCorrectedRankOneUnaryFibreIso p q hpq).hom =
      (placCorrectedRankOneUnaryFibreIso p q hpq).hom ≫
        (rigPost (shift p q hpq) grade (zeroRS 1)).functor.singNerveMap := by
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨i, w⟩, hi⟩
  change i = grade at hi
  subst i
  rfl

/-- The actual marked unary fibre evaluation intertwines the corrected Adams
map and the singularization of the original grading-fibre endomorphism. -/
theorem placCorrectedRankOneUnaryFibreEvaluation_adams :
    fibreAdams p q hpq ≫ placCorrectedRankOneUnaryFibreEvaluation p q hpq =
      placCorrectedRankOneUnaryFibreEvaluation p q hpq ≫ (Sg).map (f p q) := by
  let a₀ := shift p q hpq
  let H : RigSHom (R).X (R).X := a₀.val
  let Z := (zSecIso R 1 grade).hom
  have eval :
      (rigPost a₀ grade (zeroRS 1)).functor.singNerveMap ≫ rigidEvalAug R X grade (zeroRS 1) =
        rigidEvalAug R X grade (zeroRS 1) ≫ (Sg).map (H.φ 1 grade (zeroRS 1)) :=
    NatTrans.congr_app (rigidEvalNat_post a₀ grade) (zeroRS 1)
  have hZ : Z = (zeroSectionFiberIso (R).X 1 grade).hom := by
    apply NatTrans.ext
    funext K
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    let y := ((R).X.emb 1 grade (zeroRS 1)).app K x
    change (R).X.zeroProjVal 1 K y.val = y.val
    exact (R).X.zeroProjVal_of_inZero 1 K ⟨grade, x, rfl⟩
  have section_eq : Z ≫ f p q = H.φ 1 grade (zeroRS 1) ≫ Z := by
    rw [hZ]
    exact zeroSectionFiberIso_natural (R).X H 1 grade
  have sing_section :
      (Sg).map (H.φ 1 grade (zeroRS 1)) ≫ (Sg).map Z = (Sg).map Z ≫ (Sg).map (f p q) := by
    rw [← Functor.map_comp, ← Functor.map_comp, section_eq]
  unfold placCorrectedRankOneUnaryFibreEvaluation
  rw [← Category.assoc, ← Category.assoc, correctedBarShift]
  simp only [Category.assoc]
  rw [← Category.assoc ((rigPost a₀ grade (zeroRS 1)).functor.singNerveMap), eval,
    Category.assoc]
  exact congrArg (fun m => (placCorrectedRankOneUnaryFibreIso p q hpq).hom ≫
    rigidEvalAug R X grade (zeroRS 1) ≫ m) sing_section

private abbrev actualEvaluation :=
  SSet.toTop.map (placCorrectedRankOneUnaryFibreEvaluation p q hpq) ≫
    sSetTopAdj.counit.app (SSet.toTop.obj (fibre p q))

/-- The actual fibre comparison after the singular realization counit. -/
def placCorrectedRankOneUnaryToOriginalFibre :
    C(unaryReal p q hpq, SSet.toTop.obj (fibre p q)) :=
  (actualEvaluation p q hpq).hom

theorem placCorrectedRankOneUnaryToOriginalFibre_adams (x : unaryReal p q hpq) :
    placCorrectedRankOneUnaryToOriginalFibre p q hpq (unaryAdams p q hpq x) =
      b p q (placCorrectedRankOneUnaryToOriginalFibre p q hpq x) := by
  let e := placCorrectedRankOneUnaryFibreEvaluation p q hpq
  let c := sSetTopAdj.counit.app (SSet.toTop.obj (fibre p q))
  let A := SSet.toTop.map (f p q)
  have h : SSet.toTop.map (fibreAdams p q hpq) ≫ actualEvaluation p q hpq =
      actualEvaluation p q hpq ≫ A := by
    have hn := sSetTopAdj.counit.naturality A
    change SSet.toTop.map ((Sg).map (f p q)) ≫ c = c ≫ A at hn
    change SSet.toTop.map (fibreAdams p q hpq) ≫ SSet.toTop.map e ≫ c =
      (SSet.toTop.map e ≫ c) ≫ A
    rw [← Category.assoc, ← Functor.map_comp, placCorrectedRankOneUnaryFibreEvaluation_adams,
      Functor.map_comp, Category.assoc, hn, Category.assoc]
  exact ConcreteCategory.congr_hom h x

/-- The marked corrected unary interval maps to the original localized
rank-one torus by the genuine fibre evaluation on the entire interval. -/
def placCorrectedRankOneUnaryToOriginalLocalizedTorus :
    C(Torus (unaryAdams p q hpq), Torus (a p q)) :=
  let I := (placMarkedLocalizedRankOneTorusHomeo p q).symm
  (⟨I, I.continuous⟩ : C(Torus (b p q), Torus (a p q))).comp
    (map (unaryAdams p q hpq) (b p q) (placCorrectedRankOneUnaryToOriginalFibre p q hpq)
      (placCorrectedRankOneUnaryToOriginalFibre_adams p q hpq))

end StableAdams.PLocalStableAdamsConjecture
