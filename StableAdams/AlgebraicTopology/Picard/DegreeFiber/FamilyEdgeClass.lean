module

public import StableAdams.AlgebraicTopology.Picard.PLocal.FamilyEdge
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.HomotopyComp
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Quasicategory.Core.ParallelEdgeCut
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat
open StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.ConnectiveComplexKTheory.EvenSphere
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (d : ℤ)

private abbrev P := presentation p
private abbrev M := monoidalPresentation p
private abbrev inclusion := (CoCart.fib (P p) (CoCart.vtx 1)).ι
private abbrev H := Φ p

/-- Include the actual degree fibre into the original unary localized
spectrum fibre, where the established `Φ` takes edge classes. -/
def originalPicardDegreeToFibre : originalPicardCoreDegreeFiber p d ⟶ fibre p :=
  originalPicardCoreDegreeFiberInclusion p d ≫ coreIncl (S := full p)

@[reassoc]
theorem originalPicardDegreeToFibre_inclusion :
    originalPicardDegreeToFibre p d ≫ inclusion p =
      originalPicardCoreDegreeFiberInclusion p d ≫ InvertibleFiberCore.originalInclusion (P p) (M p) :=
  Category.assoc _ _ _

omit [Fact p.Prime] in
private theorem fibre_inclusion_app_injective (K : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclusion p).app K) :=
  Subtype.val_injective

omit [Fact p.Prime] in
theorem originalPicardFamEdge_ambient {A B : SObj CofSp 1} (a : A ⟶ B) :
    ((famEdge p a).map (inclusion p)).edge =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋1⦌)
        ((((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1)).app (op ⦋1⦌))
          (ComposableArrows.mk₁ a)) := by
  rw [show ((famEdge p a).map (inclusion p)).edge =
    (inclusion p).app (op ⦋1⦌) (famEdge p a).edge from rfl, famEdge_edge]
  have h := fibIso_inv_ι (specY (WJp p)) (CoCart.pt 1) (CoCart.vtx 1) (vtx_eq 1)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
    ((StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p)).app (op ⦋1⦌) (nerve.edgeMk a).edge)

private abbrev objOf (x : (originalPicardCoreDegreeFiber p d) _⦋0⦌) : h2 (fibre p) :=
  SSet.Truncated.HomotopyCategory₂.mk ((originalPicardDegreeToFibre p d).app (op ⦋0⦌) x)

private abbrev edgeOf {x y : (originalPicardCoreDegreeFiber p d) _⦋0⦌}
    (e : (originalPicardCoreDegreeFiber p d).Edge x y) :=
  e.map (originalPicardDegreeToFibre p d)

/-- Equality of the underlying ambient simplices suffices to read the
actual fibre edge as a family-map class, with its original endpoints. -/
theorem originalPicardDegreeToFibre_familyClass
    {x y : (originalPicardCoreDegreeFiber p d) _⦋0⦌}
    (e : (originalPicardCoreDegreeFiber p d).Edge x y) {A B : SObj CofSp 1} (a : A ⟶ B)
    (picture : ((edgeOf p d e).map (inclusion p)).edge = ((famEdge p a).map (inclusion p)).edge) :
    ∃ (hx : (originalPicardDegreeToFibre p d).app (op ⦋0⦌) x = vtx p A)
      (hy : (originalPicardDegreeToFibre p d).app (op ⦋0⦌) y = vtx p B),
      cls (edgeOf p d e) =
        eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hx) ≫ cls (famEdge p a) ≫
          eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hy.symm) := by
  have equal : (edgeOf p d e).edge = (famEdge p a).edge :=
    fibre_inclusion_app_injective p (op ⦋1⦌) picture
  have hx := (edgeOf p d e).src_eq.symm.trans
    ((congrArg ((fibre p).δ 1) equal).trans (famEdge p a).src_eq)
  have hy := (edgeOf p d e).tgt_eq.symm.trans
    ((congrArg ((fibre p).δ 0) equal).trans (famEdge p a).tgt_eq)
  exact ⟨hx, hy, cls_eq_of_edge (edgeOf p d e) (famEdge p a) hx hy equal⟩

private def familyChart {x : (originalPicardCoreDegreeFiber p d) _⦋0⦌}
    {A : SObj CofSp 1} (h : (originalPicardDegreeToFibre p d).app (op ⦋0⦌) x = vtx p A) :
    (H p).obj (objOf p d x) ≅ (cofLocW p).Q.obj ((fib1 (C := CofSp)).obj A) :=
  eqToIso (congrArg (fun z => (H p).obj (SSet.Truncated.HomotopyCategory₂.mk z)) h) ≪≫ ΦvtxIso p A

private theorem readFamily {x y : (originalPicardCoreDegreeFiber p d) _⦋0⦌}
    (e : (originalPicardCoreDegreeFiber p d).Edge x y) {A B : SObj CofSp 1} (a : A ⟶ B)
    {hx : (originalPicardDegreeToFibre p d).app (op ⦋0⦌) x = vtx p A}
    {hy : (originalPicardDegreeToFibre p d).app (op ⦋0⦌) y = vtx p B}
    (he : cls (edgeOf p d e) =
      eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hx) ≫ cls (famEdge p a) ≫
        eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hy.symm)) :
    (H p).map (cls (edgeOf p d e)) = (familyChart p d hx).hom ≫
      (cofLocW p).Q.map ((fib1 (C := CofSp)).map a) ≫ (familyChart p d hy).inv := by
  rw [he, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, Φ_map_famEdge]
  simp only [familyChart, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc]

/-- An ambient family map representing an edge of a Kan degree fibre
becomes invertible in the original localization. -/
theorem originalPicardDegreeFamilyArrow_isIso
    {x y : (originalPicardCoreDegreeFiber p d) _⦋0⦌}
    (e : (originalPicardCoreDegreeFiber p d).Edge x y) {A B : SObj CofSp 1} (a : A ⟶ B)
    (picture : ((edgeOf p d e).map (inclusion p)).edge = ((famEdge p a).map (inclusion p)).edge) :
    IsIso ((cofLocW p).Q.map ((fib1 (C := CofSp)).map a)) := by
  let := originalPicardCoreDegreeFiber_kan p d
  let h := isIso_cls_kanEdge_map (originalPicardDegreeToFibre p d) e
  obtain ⟨hx, hy, he⟩ := originalPicardDegreeToFibre_familyClass p d e a picture
  have localized : IsIso ((H p).map (cls (edgeOf p d e))) := Functor.map_isIso (H p) _
  rw [readFamily p d e a (hx := hx) (hy := hy) he] at localized
  simpa only [isIso_comp_left_iff, isIso_comp_right_iff] using localized

/-- Read the realized loop of the two parallel arms as the conjugate
localized family roof. The endpoint chart agrees for both arms. -/
theorem originalPicardDegreeFamilyCut_class
    {x y : (originalPicardCoreDegreeFiber p d) _⦋0⦌}
    (e₀ e₁ : (originalPicardCoreDegreeFiber p d).Edge x y)
    {A B : SObj CofSp 1} (a₀ a₁ : A ⟶ B)
    (picture₀ : ((edgeOf p d e₀).map (inclusion p)).edge = ((famEdge p a₀).map (inclusion p)).edge)
    (picture₁ : ((edgeOf p d e₁).map (inclusion p)).edge = ((famEdge p a₁).map (inclusion p)).edge)
    [IsIso ((cofLocW p).Q.map ((fib1 (C := CofSp)).map a₀))] :
    ∃ (i : (H p).obj (objOf p d y) ≅ (cofLocW p).Q.obj ((fib1 (C := CofSp)).obj B))
      (σ : (Core.LMap y y) _⦋0⦌),
      FundamentalGroup.fromPath ⟦positiveEdgeCut e₀ e₁⟧ = edgeLoop y σ ∧
      (H p).map (cls (edgeOf p d (cutLoopEdge σ))) =
        i.hom ≫ inv ((cofLocW p).Q.map ((fib1 (C := CofSp)).map a₀)) ≫
          (cofLocW p).Q.map ((fib1 (C := CofSp)).map a₁) ≫ i.inv := by
  let := originalPicardCoreDegreeFiber_kan p d
  let := isIso_cls_kanEdge_map (originalPicardDegreeToFibre p d) e₀
  obtain ⟨σ, hσ, hs⟩ := positiveEdgeCut_kan_lmap_readout (originalPicardDegreeToFibre p d) e₀ e₁
  obtain ⟨hx, hy, h₀⟩ := originalPicardDegreeToFibre_familyClass p d e₀ a₀ picture₀
  obtain ⟨_, _, h₁⟩ := originalPicardDegreeToFibre_familyClass p d e₁ a₁ picture₁
  let j := familyChart p d hx
  let i := familyChart p d hy
  let f := (cofLocW p).Q.map ((fib1 (C := CofSp)).map a₀)
  let g := (cofLocW p).Q.map ((fib1 (C := CofSp)).map a₁)
  have ha : (H p).map (cls (edgeOf p d e₀)) = j.hom ≫ f ≫ i.inv := readFamily p d e₀ a₀ h₀
  have hb : (H p).map (cls (edgeOf p d e₁)) = j.hom ≫ g ≫ i.inv :=
    readFamily p d e₁ a₁ (hx := hx) (hy := hy) h₁
  have prod : (H p).map (cls (edgeOf p d e₀)) ≫ (H p).map (cls (edgeOf p d (cutLoopEdge σ))) =
      (H p).map (cls (edgeOf p d e₁)) := by
    rw [← Functor.map_comp, hs, IsIso.hom_inv_id_assoc]
  refine ⟨i, σ, hσ, ?_⟩
  apply (cancel_epi ((H p).map (cls (edgeOf p d e₀)))).mp
  rw [prod, ha, hb]
  change j.hom ≫ g ≫ i.inv = (j.hom ≫ f ≫ i.inv) ≫ i.hom ≫ inv f ≫ g ≫ i.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]

end StableAdams.EvenPicardSpectrum.MayRectification
