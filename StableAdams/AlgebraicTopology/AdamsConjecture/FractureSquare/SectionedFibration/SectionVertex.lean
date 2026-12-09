module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.HomotopyCartesian
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ProductSquare.LocalizedGLNonzeroGrade
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vertices of the actual topological rows

* `actVtx`: an object of a continuous action category gives a vertex of the diagonal of its singular bisimplicial
  nerve; `ys_nonempty`: the rigid coordinate object space `X^I ×_k G_I^+` contains its basepoint object
  (basepoints, unit labels);
* **`wtopGL_vtx`**: every topological `GL(𝒟)` section has a vertex (the image of the base object
  under `glMayToTop`);
* `glDiskRigidSections_top_vtx`: a vertex of every section of
  `glDiskRigidSections (singularAnalyticRealization 𝟭) eT`, at every grade (the zero grade included,
  through the collapse, `guVtx`);
* **`clause2HC_componentwisePLocalization_glDiskRigidSections_all`**: clause (2) for `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭) eT)` at every grade (enumeration of
  the support), with no vertex or grade hypothesis; `clause3HC_componentwisePLocalization_glDiskRigidSections_zero_all`: clause (3) at the zero grade.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.PolarDeformationRetraction
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.FdCoord

/-- A vertex of the diagonal of the singular bisimplicial nerve of an action category, from an object. -/
def actVtx {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Monoid G]
    (α : ContRightAction X G) (x : X) :
    (diag.obj (StableAdams.SimplicialSpaceRealization.singBis α.actionCat.internalNerve)) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (ComposableArrows.mk₀ (C := α.actionCat.Obj) x)

/-- The rigid coordinate object space contains the base object. -/
theorem ys_nonempty (P : StableAdams.SectionedFibrationClassification.GradedTPC.{0}) (n : ℕ) (J : StableAdams.ConnectiveComplexKTheory.Graded.JJ n → ℕ)
    (S : RigidSubset (Fin (n + 1)) 0) : Nonempty (StableAdams.ConnectiveComplexKTheory.Graded.YS P n J S) :=
  ⟨show {y : StableAdams.ConnectiveComplexKTheory.Graded.YP P n J // StableAdams.ConnectiveComplexKTheory.Graded.RigidY P n J S y} from
    ⟨show KProd _ _ from (show KPi _ from fun t => P.pt (J t), show StableAdams.SectionedFibrationClassification.GPlus _ _ from fun _ => 1),
      fun _ _ => rfl⟩⟩

/-- **Every topological `GL(𝒟)` section has a vertex.** -/
def wtopGL_vtx (n : ℕ) (I : Vec n) (S : RS n) : (StableAdams.ArithmeticFractureSquare.ModP.Et.WtopGL n I).obj S _⦋0⦌ :=
  (StableAdams.ArithmeticFractureSquare.ModP.Et.glMayToTop n I S).app _ (actVtx _
    ((StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay.fibSHomeo _ _ _ _).symm (ys_nonempty _ _ _ _).some))

/-- The vertex of a collapsed lifted section. -/
def guVtx {J : Type} [Category J] (W : J ⥤ SSet.{0}) (c : Prop) (j : J) (w : W.obj j _⦋0⦌) :
    ((GU W c).obj j) _⦋0⦌ :=
  Quot.mk _ (ULift.up w)

/-- The vertices of the actual topological `GL` row. -/
def glDiskRigidSections_top_vtx (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) (S : RS n) :
    (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S) _⦋0⦌ :=
  guVtx (WtopGL n I) _ S (wtopGL_vtx n I S)

variable (p : ℕ) [Fact p.Prime]

open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc in
/-- **Clause (2) for `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` at every grade**, unconditionally. -/
theorem clause2HC_componentwisePLocalization_glDiskRigidSections_all (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n k : ℕ} (I : Vec n) (U : RS n)
    (s : Fin k ≃ {t // t ∈ StableAdams.ConnectiveComplexKTheory.GammaBar.Sv U}) :
    Clause2HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X I U (fun r => FinPt.proj n (s r).1) := by
  by_cases hI : I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
  · exact clause2HC_componentwisePLocalization_glDiskRigidSections_zero p eT I hI U _ (glDiskRigidSections_top_vtx eT n I U)
  · exact clause2HC_componentwisePLocalization_glDiskRigidSections_ne p I U eT hI s (glDiskRigidSections_top_vtx eT n I U)

open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc in
/-- **Clause (3) for `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` at the zero grade**, unconditionally. -/
theorem clause3HC_componentwisePLocalization_glDiskRigidSections_zero_all (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (hI : I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m)) (U : RS m) :
    Clause3HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X d I U :=
  clause3HC_componentwisePLocalization_glDiskRigidSections_zero p eT d I hI U (glDiskRigidSections_top_vtx eT m I U)

end StableAdams.ArithmeticFractureSquare.FdCoord

open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture AlgebraicGeometry Opposite
open StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open MonoidalCategory
