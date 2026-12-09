module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.ConeProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.KificationNaturality
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid realization identifications in `Wtop`'s own vocabulary, and `τ̃`

The identifications can be typed through `anSO (rigN …)` over `SpecC`; the actual sections `WtopEN`, `WtopGL`
and `tauTop` are typed through `Zan (rigC …).obj` over `specC`, and comparing the two forces expensive unfolding
(`instTopologicalSpaceQ` arguments). Here the rigid realization legs are restated natively:

* `legENW`, `legGLW`, `enIsoW`, `glIsoW`: `realizedEN/DGL_rigidRealLeg` and the resulting identifications
  `Sing |rigC|^{an} ≅ Sing Q(N(|O_J|_{up S} ⋊ N_J / GL_J))`, with domain literally `Wtop.obj (rigC …)`;
* `tauφW`: `whiskerRight (homRC τ̃).hom ptFunctor`, so that `Wtop.map (homRC τ̃) = Sing (map tauφW)` holds by
  unfolding (`wtop_map_tauW`);
* `legTauW_pt` (`realizedTau_rigidRealLeg`) and **`tauIsoW_sq`**, the `Sing`-level `τ̃` square.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP
 StableAdams.ArithmeticFractureSquare.PathModels
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable {n : ℕ} (I : Vec n)

/-- The rigid realization leg for `(𝒟¹, N)` in `Wtop`'s vocabulary. -/
def legENW (S : RS n) :
    StableAdams.SimplicialSpaceRealization.Qk (Zan (rigC fixedEN lftC (lft_hR fixedEN goodFactors_EN) (vecI I) (nz S.carrier)).obj) ≃ₜ
      StableAdams.SimplicialSpaceRealization.Q (enNerve n I S) :=
  realizedEN_rigidRealLeg (vecI I) (nz S.carrier)

/-- The rigid realization leg for `(𝒟, GL)` in `Wtop`'s vocabulary. -/
def legGLW (S : RS n) :
    StableAdams.SimplicialSpaceRealization.Qk (Zan (rigC fixedDGL lftC (lft_hR fixedDGL goodFactors_DGL) (vecI I) (nz S.carrier)).obj) ≃ₜ
      StableAdams.SimplicialSpaceRealization.Q (glNerve n I S) :=
  realizedDGL_rigidRealLeg (vecI I) (nz S.carrier)

/-- The normalizer identification on `Wtop.obj (rigC …)`. -/
abbrev enIsoW (S : RS n) :
    TopCat.toSSet.obj (realAn (rigC fixedEN lftC (lft_hR fixedEN goodFactors_EN) (vecI I) (nz S.carrier)).obj) ≅
      TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q (enNerve n I S))) :=
  (singKifyIso (realAn (rigC fixedEN lftC (lft_hR fixedEN goodFactors_EN) (vecI I) (nz S.carrier)).obj)).symm ≪≫
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo (legENW I S))

/-- The general-linear identification on `Wtop.obj (rigC …)`. -/
abbrev glIsoW (S : RS n) :
    TopCat.toSSet.obj (realAn (rigC fixedDGL lftC (lft_hR fixedDGL goodFactors_DGL) (vecI I) (nz S.carrier)).obj) ≅
      TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q (glNerve n I S))) :=
  (singKifyIso (realAn (rigC fixedDGL lftC (lft_hR fixedDGL goodFactors_DGL) (vecI I) (nz S.carrier)).obj)).symm ≪≫
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo (legGLW I S))

/-- The realized `τ̃` in `Wtop`'s vocabulary. -/
abbrev tauφW (S : RS n) :
    Zan (rigC fixedEN lftC (lft_hR fixedEN goodFactors_EN) (vecI I) (nz S.carrier)).obj ⟶
      Zan (rigC fixedDGL lftC (lft_hR fixedDGL goodFactors_DGL) (vecI I) (nz S.carrier)).obj :=
  Functor.whiskerRight (homRC goodFactors_EN goodFactors_DGL (sphereTauHom (B := specC)) (vecI I) (nz S.carrier)).hom
    ptFunctor

theorem wtop_map_tauW (S : RS n) :
    Wtop.map (homRC goodFactors_EN goodFactors_DGL (sphereTauHom (B := specC)) (vecI I) (nz S.carrier)) =
      TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (tauφW I S))) := by
  unfold Wtop
  rfl

/-- **The rigid realization legs are natural for `τ̃`** (`realizedTau_rigidRealLeg`), in `Wtop`'s vocabulary. -/
theorem legTauW_pt (S : RS n) (x) :
    legGLW I S (StableAdams.SimplicialSpaceRealization.kmap (tauφW I S) x) = tauΦ I S (legENW I S x) := by
  have h := realizedTau_rigidRealLeg (vecI I) (nz S.carrier) x
  have e : tauφW I S = Functor.whiskerRight (homSimpCoord (sphereTauHom SpecC) (I := vecI I) (nz S.carrier)).diagHom
      ptFunctor := rfl
  delta legGLW legENW tauΦ realizedDGL_rigidRealLeg realizedEN_rigidRealLeg
  rw [e]
  with_reducible exact h

/-- **The `Sing`-level `τ̃` square on the actual sections.** -/
theorem tauIsoW_sq (S : RS n) :
    TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (tauφW I S))) ≫ (glIsoW I S).hom =
      (enIsoW I S).hom ≫ TopCat.toSSet.map (TopCat.ofHom (tauΦ I S)) :=
  kifyIso_square (tauφW I S) (legENW I S) (legGLW I S) (tauΦ I S) (legTauW_pt I S)

end StableAdams.ArithmeticFractureSquare.ModP.Et
