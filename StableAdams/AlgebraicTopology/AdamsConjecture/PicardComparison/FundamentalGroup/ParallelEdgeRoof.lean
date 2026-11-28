module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.PicardMapRestriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LaxTopChain
public import StableAdams.AlgebraicTopology.Picard.PLocal.FamilyEdge
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.HomotopyComp
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardTarget
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.FamilyEdgeClass
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace
open StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.EvenSphere
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev S := nativeMaySubdivisionGrade p k
private abbrev deg : ℤ := 2 * (k : ℤ)
private abbrev stage := originalMaySubdivisionCoreStage p k
private abbrev chain (s : (S p k) _⦋1⦌) :=
  (originalMaySubdivisionGradeChain p k).app (op ⦋1⦌) s
private abbrev fibreInclusion :=
  (CoCart.fib (presentation p) (CoCart.vtx 1)).ι
private abbrev toFibre := originalPicardDegreeToFibre p (deg k)

/-- The unary spectrum family on an exact May subdivision edge before localization. -/
def originalMaySubdivisionEdgeFamily (s : (S p k) _⦋1⦌) : ComposableArrows (SObj CofSp 1) 1 :=
  nativeMayFibreChain (X p) (originalMayStrictLaws p) (chain p k s)
    (originalMaySubdivisionGradeChain_constantTag p k 1 s)

private abbrev family := originalMaySubdivisionEdgeFamily p k
private abbrev J := nerve (simplexCategoryOf (mayOperatorBar (X p)))
abbrev originalMaySubdivisionFamilyArrow (s : (S p k) _⦋1⦌) :=
  (family p k s).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

private theorem originalMaySubdivisionEdgeFamily_mk₁ (s : (S p k) _⦋1⦌) :
    ComposableArrows.mk₁ (originalMaySubdivisionFamilyArrow p k s) = family p k s := by
  refine ComposableArrows.ext₁ (F := ComposableArrows.mk₁ (originalMaySubdivisionFamilyArrow p k s))
    (G := family p k s) rfl rfl ?_
  simp

theorem originalMaySubdivisionEdgeFamily_ambient
    {x y : (S p k) _⦋0⦌} (e : (S p k).Edge x y) :
    (((e.map (stage p k)).map (toFibre p k)).map (fibreInclusion p)).edge =
      ((famEdge p (originalMaySubdivisionFamilyArrow p k e.edge)).map (fibreInclusion p)).edge := by
  have compass : (stage p k ≫ toFibre p k) ≫ fibreInclusion p =
      originalMaySubdivisionGradeChain p k ≫
        (mayOperatorBarSpectrumOverBase (X p) p (originalMayStrictLaws p)).left := by
    rw [Category.assoc, originalPicardDegreeToFibre_inclusion, originalMaySubdivisionCoreStage_ambient]
  have exactImage := ConcreteCategory.congr_hom (NatTrans.congr_app compass (op ⦋1⦌)) e.edge
  rw [originalPicardFamEdge_ambient]
  let localize := (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1)
  let i := fiberIncl (specY (WJp p)) (CoCart.pt 1)
  have familyImage := nativeMaylocalizedFiber_image_fibreChain (X p) p (originalMayStrictLaws p)
    (chain p k e.edge) (originalMaySubdivisionGradeChain_constantTag p k 1 e.edge)
  exact exactImage.trans (familyImage.trans (congrArg
    (fun c : ComposableArrows (SObj CofSp 1) 1 => i.app (op ⦋1⦌) (localize.app (op ⦋1⦌) c))
    (originalMaySubdivisionEdgeFamily_mk₁ p k e.edge).symm))

private theorem chain_obj_eq_of_parallel {x y : (S p k) _⦋0⦌} (e f : (S p k).Edge x y) (i : Fin 2) :
    (chain p k e.edge).obj i = (chain p k f.edge).obj i := by
  let q := originalMaySubdivisionGradeChain p k
  fin_cases i
  · have z := (e.map q).src_eq.trans (f.map q).src_eq.symm
    exact congrArg (fun r : (J p) _⦋0⦌ => r.obj 0) z
  · have z := (e.map q).tgt_eq.trans (f.map q).tgt_eq.symm
    exact congrArg (fun r : (J p) _⦋0⦌ => r.obj 0) z

theorem originalMaySubdivisionEdgeFamily_obj_eq_of_parallel {x y : (S p k) _⦋0⦌}
    (e f : (S p k).Edge x y) (i : Fin 2) :
    (family p k e.edge).obj i = (family p k f.edge).obj i := by
  have h₁ := nativeMayFibreChain_obj (X p) (originalMayStrictLaws p) (chain p k e.edge)
    (originalMaySubdivisionGradeChain_constantTag p k 1 e.edge) i
  have h₂ := nativeMayFibreChain_obj (X p) (originalMayStrictLaws p) (chain p k f.edge)
    (originalMaySubdivisionGradeChain_constantTag p k 1 f.edge) i
  have common : HEq (mayOperatorBarGrothObj (X p) ((chain p k e.edge).obj i)).fiber
      (mayOperatorBarGrothObj (X p) ((chain p k f.edge).obj i)).fiber := by
    rw [chain_obj_eq_of_parallel p k e f i]
  exact eq_of_heq (h₁.trans (common.trans h₂.symm))

/-- The terminal family arrow expressed at the initial arm's objects. -/
def originalMaySubdivisionParallelFamilyArrow {x y : (S p k) _⦋0⦌} (e f : (S p k).Edge x y) :
    (family p k e.edge).obj 0 ⟶ (family p k e.edge).obj 1 :=
  eqToHom (originalMaySubdivisionEdgeFamily_obj_eq_of_parallel p k e f 0) ≫
    originalMaySubdivisionFamilyArrow p k f.edge ≫
      eqToHom (originalMaySubdivisionEdgeFamily_obj_eq_of_parallel p k e f 1).symm

private theorem mk₁_eq_transport {C : Type*} [Category* C] {A B A' B' : C}
    (h₀ : A = A') (h₁ : B = B') (f : A' ⟶ B') :
    ComposableArrows.mk₁ (eqToHom h₀ ≫ f ≫ eqToHom h₁.symm) = ComposableArrows.mk₁ f := by
  subst A' B'
  simp

theorem originalMaySubdivisionParallelFamilyArrow_ambient
    {x y : (S p k) _⦋0⦌} (e f : (S p k).Edge x y) :
    (((f.map (stage p k)).map (toFibre p k)).map (fibreInclusion p)).edge =
      ((famEdge p (originalMaySubdivisionParallelFamilyArrow p k e f)).map (fibreInclusion p)).edge := by
  rw [originalMaySubdivisionEdgeFamily_ambient p k f, originalPicardFamEdge_ambient,
    originalPicardFamEdge_ambient]
  let localize := (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1)
  let i := fiberIncl (specY (WJp p)) (CoCart.pt 1)
  exact congrArg (fun c : ComposableArrows (SObj CofSp 1) 1 =>
    i.app (op ⦋1⦌) (localize.app (op ⦋1⦌) c))
    (mk₁_eq_transport
      (originalMaySubdivisionEdgeFamily_obj_eq_of_parallel p k e f 0)
      (originalMaySubdivisionEdgeFamily_obj_eq_of_parallel p k e f 1)
      (originalMaySubdivisionFamilyArrow p k f.edge)).symm

theorem originalMaySubdivisionParallelFamilyCut
    {x y : (S p k) _⦋0⦌} (e f : (S p k).Edge x y)
    [IsIso ((cofLocW p).Q.map ((fib1 (C := CofSp)).map (originalMaySubdivisionFamilyArrow p k e.edge)))] :
    let y' := (stage p k).app (op ⦋0⦌) y
    let Y : h2 (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibre p) := SSet.Truncated.HomotopyCategory₂.mk
      ((toFibre p k).app (op ⦋0⦌) y')
    ∃ (i : (Φ p).obj Y ≅ (cofLocW p).Q.obj ((fib1 (C := CofSp)).obj ((family p k e.edge).obj 1)))
      (σ : (Core.LMap y' y') _⦋0⦌),
      FundamentalGroup.fromPath ⟦positiveEdgeCut (e.map (stage p k)) (f.map (stage p k))⟧ = edgeLoop y' σ ∧
      (Φ p).map (cls ((cutLoopEdge σ).map (toFibre p k))) =
        i.hom ≫ inv ((cofLocW p).Q.map ((fib1 (C := CofSp)).map (originalMaySubdivisionFamilyArrow p k e.edge))) ≫
          (cofLocW p).Q.map ((fib1 (C := CofSp)).map (originalMaySubdivisionParallelFamilyArrow p k e f)) ≫ i.inv :=
  originalPicardDegreeFamilyCut_class p (deg k) (e.map (stage p k)) (f.map (stage p k))
    (originalMaySubdivisionFamilyArrow p k e.edge) (originalMaySubdivisionParallelFamilyArrow p k e f)
    (originalMaySubdivisionEdgeFamily_ambient p k e) (originalMaySubdivisionParallelFamilyArrow_ambient p k e f)

end StableAdams.EvenPicardSpectrum.MayRectification
