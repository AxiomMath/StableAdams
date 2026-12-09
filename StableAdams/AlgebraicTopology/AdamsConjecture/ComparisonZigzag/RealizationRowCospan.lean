module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.CanonicalArithmeticCospan
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The topological model and its completion unit on rigid sections

* `Wtop : LFTSimp ⥤ SSet.{0}`, `A ↦ Sing |A^{an}|`, the uncompleted topological model;
* `unitTop`: the literal completion unit `R(𝟭) ⟶ R(C_p)` of `singularAnalyticRealization`, and
  `cTop = point ≫ real : pts(𝟭) ⟶ R(𝟭)` (the inclusion of the complex points into the singular
  complex of the analytic realization);
* `WtopGL n I`: the diagram of topological `GL(𝒟)` sections at `(𝐧, I)`; the rigid sections of
  `glDiskRigidSections (singularAnalyticRealization 𝟭) e` are `GU (WtopGL n I)` definitionally
  (`topGL_sec`), and on them `unitTop` is the literal completion unit `etaG` (`unitTop_sec`);
* `fTop`: the topological points arrow `f_top = τ̃_pts ≫ cTop_GL` on rigid sections.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP
 StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- **The uncompleted topological model** `A ↦ Sing |A^{an}|`. -/
def Wtop : LFTSimp ⥤ SSet.{0} where
  obj A := TopCat.toSSet.obj (realAn A.obj)
  map f := TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (Functor.whiskerRight f.hom ptFunctor)))
  map_id A := (uFF.{1, 0}).map_injective (realMap_id (Xo := A.obj) (𝟭 SSet.{0}))
  map_comp f g := (uFF.{1, 0}).map_injective
    ((realMap_comp (𝟭 SSet.{0}) f.hom g.hom).symm.trans (SSet.uliftFunctor.{1, 0}.map_comp _ _).symm)

variable (p : ℕ) [Fact p.Prime]

/-- **The literal completion unit on the topological model** `R(𝟭) ⟶ R(C_p)`. -/
def unitTop : singularAnalyticRealization (𝟭 SSet.{0}) ⟶ singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) where
  app A := SSet.uliftFunctor.{1, 0}.map (StableAdams.ArithmeticFractureSquare.Totalization.completionUnit₀ p (Wtop.obj A))
  naturality _ _ f :=
    (SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans ((congrArg SSet.uliftFunctor.{1, 0}.map
      (completionUnit₀_naturality p (Wtop.map f))).trans (SSet.uliftFunctor.{1, 0}.map_comp _ _))

/-- `cTop = point ≫ real`: the complex points into the singular complex of the analytic realization. -/
abbrev cTop : ptsF (𝟭 SSet.{0}) ⟶ singularAnalyticRealization (𝟭 SSet.{0}) := pointN (𝟭 SSet.{0}) ≫ realN (𝟭 SSet.{0})

/-- The diagram of topological `GL(𝒟)` sections at `(𝐧, I)`. -/
abbrev WtopGL (n : ℕ) (I : Vec n) : RS n ⥤ SSet.{0} :=
  secC (P := fixedDGL) lftC Wtop (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) n I

omit [Fact p.Prime] in
theorem topGL_sec (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) :
    (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) e).X.sec n I = GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) := rfl

theorem unitTop_sec (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (eR : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (n : ℕ) (I : Vec n) :
    secNat (tGL (unitTop p) eT eR) n I = etaG p (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) := rfl

/-- **The topological points arrow** `f_top = τ̃_pts ≫ cTop_GL` on rigid sections. -/
abbrev fTop (eU₁ eU₃ : Vtx (ptsF (𝟭 SSet.{0}))) (eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) :
    (ptUEN eU₁).X.sec n I ⟶ GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :=
  secNat (rigTau (ptsF (𝟭 SSet.{0})) eU₁ eU₃ ≫ tGL cTop eU₃ eT₃) n I

end StableAdams.ArithmeticFractureSquare.ModP.Et
