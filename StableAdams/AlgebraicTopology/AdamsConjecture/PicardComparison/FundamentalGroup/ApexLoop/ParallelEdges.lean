module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RectifiedEdgeImage
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependVertex
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.OnePointSourceTarget
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.SubcomplexImage
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem mayUnaryConstantSimplex_face_eq (X : PtSSet.{1}) (a : (mayUnaryCategory X).Mor) :
    (mayUnaryCategory X).singNerve.δ 1 (mayUnaryConstantSimplex X a) =
      (mayUnaryCategory X).singNerve.δ 0 (mayUnaryConstantSimplex X a) := by
  apply (TopCat.toSSetObjEquiv ((mayUnaryCategory X).internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).injective
  apply ContinuousMap.ext
  intro t
  change KArrowCat.levelMap (SimplexCategory.δ 1) (ComposableArrows.mk₁ _) =
    KArrowCat.levelMap (SimplexCategory.δ 0) (ComposableArrows.mk₁ _)
  exact ComposableArrows.ext₀ (mayUnary_src_eq_tgt X a)

theorem nativeMayUnaryBarEdge_face_eq (X : PtSSet.{1}) (a : (mayUnaryCategory X).Mor) :
    (mayOperatorBar X).δ 1 (nativeMayUnaryBarEdge X a) =
      (mayOperatorBar X).δ 0 (nativeMayUnaryBarEdge X a) := by
  let z : OpRec.El (OpRec.ofFunctor (mayOperatorBarDiagram X)) 1 :=
    CategoryTheory.Functor.elementsMk _ (CoCart.pt 1) (mayUnaryConstantSimplex X a)
  refine ComposableArrows.ext₀ ?_
  change (OpRec.elMap _ (SimplexCategory.δ 1)).obj z = (OpRec.elMap _ (SimplexCategory.δ 0)).obj z
  exact congrArg (CategoryTheory.Functor.elementsMk _ (CoCart.pt 1)) (mayUnaryConstantSimplex_face_eq X a)

theorem arrow_mk₁_id {B : Type*} [Category B] (w : B) {i j : Fin 2} (u : i ⟶ j) :
    Arrow.mk ((ComposableArrows.mk₁ (𝟙 w)).map u) = Arrow.mk (𝟙 w) := by
  have hu := leOfHom u
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd hu (by decide)
  · rfl

theorem arrow_map_mk₁_id {B D : Type*} [Category B] [Category D] (G : B ⥤ D) (w : B) {i j : Fin 2}
    (u : i ⟶ j) :
    Arrow.mk (G.map ((ComposableArrows.mk₁ (𝟙 w)).map u)) = Arrow.mk (𝟙 (G.obj w)) :=
  (congrArg G.mapArrow.obj (arrow_mk₁_id w u)).trans (by
    change Arrow.mk (G.map (𝟙 w)) = _
    rw [G.map_id])

theorem eqToHom_of_arrow_id {B : Type*} [Category B] {a c w : B} (g : a ⟶ c)
    (h : Arrow.mk g = Arrow.mk (𝟙 w)) : ∃ hc : a = c, g = eqToHom hc := by
  have h1 : a = w := congrArg (fun k : Arrow B ↦ k.left) h
  have h2 : c = w := congrArg (fun k : Arrow B ↦ k.right) h
  subst h1
  subst h2
  exact ⟨rfl, by simpa using (Arrow.mk_eq_mk_iff _ _ |>.1 h).2.2⟩

section General
universe u
variable {B : Type u} [SmallCategory B] {C : Type u} [SmallCategory C] (F : C ⥤ B) (b : B)

theorem ofPair_source_eq {x y y' : C} (f : x ⟶ y) (f' : x ⟶ y') (h : F.obj y = b) (h' : F.obj y' = b)
    (hf : F.map f ≫ eqToHom h = F.map f' ≫ eqToHom h') :
    (CommaRect.LB (nerveMap.{u,u} F) b).δ 1
        (CommaRect.ofPair (nerveMap.{u,u} F) (ComposableArrows.mk₁ f) (eqToHom h)) =
      (CommaRect.LB (nerveMap.{u,u} F) b).δ 1
        (CommaRect.ofPair (nerveMap.{u,u} F) (ComposableArrows.mk₁ f') (eqToHom h')) := by
  refine (CommaRect.map_ofPair (nerveMap.{u,u} F) (SimplexCategory.δ 1) _ _).trans
    (Eq.trans ?_ (CommaRect.map_ofPair (nerveMap.{u,u} F) (SimplexCategory.δ 1) _ _).symm)
  refine KanFill.ofPair_congr' _ _ ?_ ?_
  · exact ComposableArrows.ext₀ (by rfl)
  apply heq_of_eq
  change eqToHom rfl ≫ F.map f ≫ eqToHom h = eqToHom rfl ≫ F.map f' ≫ eqToHom h'
  rw [hf]

theorem ofPair_target_eq {x y y' : C} (f : x ⟶ y) (f' : x ⟶ y') (h : F.obj y = b) (h' : F.obj y' = b)
    (hy : y = y') :
    (CommaRect.LB (nerveMap.{u,u} F) b).δ 0
        (CommaRect.ofPair (nerveMap.{u,u} F) (ComposableArrows.mk₁ f) (eqToHom h)) =
      (CommaRect.LB (nerveMap.{u,u} F) b).δ 0
        (CommaRect.ofPair (nerveMap.{u,u} F) (ComposableArrows.mk₁ f') (eqToHom h')) := by
  subst hy
  refine (CommaRect.map_ofPair (nerveMap.{u,u} F) (SimplexCategory.δ 0) _ _).trans
    (Eq.trans ?_ (CommaRect.map_ofPair (nerveMap.{u,u} F) (SimplexCategory.δ 0) _ _).symm)
  refine KanFill.ofPair_congr' _ _ ?_ ?_
  · exact ComposableArrows.ext₀ (by rfl)
  apply heq_of_eq
  change eqToHom rfl ≫ F.map (𝟙 y) ≫ eqToHom h = eqToHom rfl ≫ F.map (𝟙 y) ≫ eqToHom h'
  rfl

end General

private abbrev d₁ := op ⦋1⦌
private abbrev one := FinPt.of 1

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

theorem mayF4_firstTag_arrow_eqToHom {t : simplexCategoryOf (mayOperatorBar X)}
    (f : edgeElement (mayF4BarEdge X J g) ⟶ t) :
    ∃ hc : (firstTag (mayOperatorBarTag X)).obj (edgeElement (mayF4BarEdge X J g)) =
        (firstTag (mayOperatorBarTag X)).obj t,
      (firstTag (mayOperatorBarTag X)).map f = eqToHom hc := by
  refine eqToHom_of_arrow_id (w := CoCart.pt 1) _ ((firstTag_arrow (mayOperatorBarTag X) f).trans ?_)
  exact arrow_map_mk₁_id (OpRec.elTag (OpRec.ofFunctor (mayOperatorBarDiagram X)) 1) _ _

theorem apexInitial_base :
    ((mayOperatorBarFirstProjection X).app d₁ (mayF4InitialSubdivisionEdge X J g)).obj (Fin.last 1) =
      CoCart.pt 1 := by
  change ((nerveMap (firstTag (mayOperatorBarTag X))).app d₁
    (mayF4InitialSubdivisionEdge X J g)).obj (Fin.last 1) = _
  rw [nerveMap_firstTag]
  change ((mayOperatorBarTag X).app d₁
    ((firstVertexMap (mayOperatorBar X)).app d₁ (mayF4InitialSubdivisionEdge X J g))).obj (Fin.last 1) = _
  rw [mayF4InitialSubdivision_first]
  rfl

theorem apexTerminal_base :
    ((mayOperatorBarFirstProjection X).app d₁ (mayF4SubdivisionEdge X J g)).obj (Fin.last 1) = CoCart.pt 1 := by
  change ((nerveMap (firstTag (mayOperatorBarTag X))).app d₁
    (mayF4SubdivisionEdge X J g)).obj (Fin.last 1) = _
  rw [nerveMap_firstTag]
  change ((mayOperatorBarTag X).app d₁
    ((firstVertexMap (mayOperatorBar X)).app d₁ (mayF4SubdivisionEdge X J g))).obj (Fin.last 1) = _
  rw [mayF4Subdivision_first]
  rfl

private abbrev K := PtSSet.toSSet.obj ((PicardGamma.gamma (mayOperatorBarFirstProjection X)).obj.obj one)
private abbrev N := (GammaNormalize.quotientMap (PicardGamma.diagram (mayOperatorBarFirstProjection X))).app one

theorem mayF4Rectified_source_eq :
    (K X).δ 1 (mayF4RectifiedInitialEdge X J g) = (K X).δ 1 (mayF4RectifiedEdge X J g) := by
  obtain ⟨hc, hg⟩ := mayF4_firstTag_arrow_eqToHom X J g (initialVertexArrow (mayF4BarEdge X J g))
  obtain ⟨hc', hg'⟩ := mayF4_firstTag_arrow_eqToHom X J g (terminalVertexArrow (mayF4BarEdge X J g))
  have h1 : (firstTag (mayOperatorBarTag X)).obj (initialVertexElement (mayF4BarEdge X J g)) =
      CoCart.pt 1 := apexInitial_base X J g
  have h2 : (firstTag (mayOperatorBarTag X)).obj (terminalVertexElement (mayF4BarEdge X J g)) =
      CoCart.pt 1 := apexTerminal_base X J g
  have key := ofPair_source_eq (firstTag (mayOperatorBarTag X)) (CoCart.pt 1)
    (initialVertexArrow (mayF4BarEdge X J g)) (terminalVertexArrow (mayF4BarEdge X J g))
    h1 h2 (by rw [hg, hg', eqToHom_trans, eqToHom_trans])
  exact (NatTrans.naturality_apply (N X) (SimplexCategory.δ 1).op _).symm.trans
    ((congrArg ((N X).app (op ⦋0⦌)) key).trans
      (NatTrans.naturality_apply (N X) (SimplexCategory.δ 1).op _))

theorem mayF4Rectified_target_eq :
    (K X).δ 0 (mayF4RectifiedInitialEdge X J g) = (K X).δ 0 (mayF4RectifiedEdge X J g) := by
  have hy : initialVertexElement (mayF4BarEdge X J g) = terminalVertexElement (mayF4BarEdge X J g) :=
    congrArg (fun v ↦ (ULiftHom.objUp ((mayOperatorBar X).elementsMk (op ⦋0⦌) v) :
      simplexCategoryOf (mayOperatorBar X)))
      (nativeMayUnaryBarEdge_face_eq X (mayF4UnaryArrow X J g))
  have key := ofPair_target_eq (firstTag (mayOperatorBarTag X)) (CoCart.pt 1)
    (initialVertexArrow (mayF4BarEdge X J g)) (terminalVertexArrow (mayF4BarEdge X J g))
    (apexInitial_base X J g) (apexTerminal_base X J g) hy
  exact (NatTrans.naturality_apply (N X) (SimplexCategory.δ 0).op _).symm.trans
    ((congrArg ((N X).app (op ⦋0⦌)) key).trans
      (NatTrans.naturality_apply (N X) (SimplexCategory.δ 0).op _))

end StableAdams.EvenPicardSpectrum.MayRectification
