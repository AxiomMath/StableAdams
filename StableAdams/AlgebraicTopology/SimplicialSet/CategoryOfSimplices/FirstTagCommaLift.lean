module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstTagCommaIndex
public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependChain
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite StableAdams.SectionedFibrationClassification.CommaRect Simplicial

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
universe u

variable {L : SSet.{u}} {s t : simplexCategoryOf L}

theorem simplexDimension_injective {f g : s ⟶ t} (h : (simplexDimension L).map f = (simplexDimension L).map g) :
    f = g := ULift.ext (Functor.Elements.Hom.ext h)

def simplexElemArrow (θ : (ULiftHom.objDown t).1.unop ⟶ (ULiftHom.objDown s).1.unop)
    (h : L.map θ.op (ULiftHom.objDown s).2 = (ULiftHom.objDown t).2) : s ⟶ t := ⟨⟨θ.op, h⟩⟩

variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B) (b : B)
variable {x : CostructuredArrow (firstTag π) b}

def firstCommaHomOfIndex {z z' : FirstCommaOver π b x} (a : z.right ⟶ z'.right)
    (h : ((simplexDimension (LB π b)).map a).unop ≫ firstCommaIndex π b z = firstCommaIndex π b z') :
    z ⟶ z' := StructuredArrow.homMk a (by
  apply CostructuredArrow.ext
  apply simplexDimension_injective
  apply (cancel_mono ((firstCommaDimension π b).hom.app z'.right)).mp
  have hh := congrArg Quiver.Hom.op h
  change ((simplexDimension K).map z.hom.left ≫ (firstCommaDimension π b).hom.app z.right) ≫ _ = _ at hh
  rw [Category.assoc, ← (firstCommaDimension π b).hom.naturality, ← Category.assoc] at hh
  change (simplexDimension K).map (z.hom.left ≫ ((firstCommaFunctor π b).map a).left) ≫ _ = _
  rw [Functor.map_comp]
  exact hh)

section
variable (t : simplexCategoryOf (LB π b))
    (θ : (ULiftHom.objDown t).1.unop ⟶ (ULiftHom.objDown x.left).1.unop)
    (h : K.map θ.op (ULiftHom.objDown x.left).2 =
      (pullback.fst π (fgt b)).app (ULiftHom.objDown t).1 (ULiftHom.objDown t).2)
    (hZero : θ.toOrderHom 0 = 0)
    (hLabel : (commaLabel b (firstTag π)).obj x =
      (((pullback.snd π (fgt b)).app (ULiftHom.objDown t).1) (ULiftHom.objDown t).2).obj 0)

def firstCommaZeroLift : FirstCommaOver π b x := by
  let y := (firstCommaFunctor π b).obj t
  let a : x.left ⟶ (simplexCategoryMap (pullback.fst π (fgt b))).obj t := simplexElemArrow θ h
  let aa := a ≫ eqToHom (firstCommaFunctor_left π b t).symm
  have e := hLabel.trans (firstCommaFunctor_over π b t).symm
  have hTag : (firstTag π).obj x.left = (firstTag π).obj y.left := congrArg Over.left e
  have hLab : eqToHom hTag ≫ y.hom = x.hom := by
    have hw := Over.w (eqToHom e)
    rw [Over.eqToHom_left] at hw
    exact hw
  have ha : Arrow.mk ((firstTag π).map a) = Arrow.mk (𝟙 ((firstTag π).obj x.left)) := by
    refine (firstTag_arrow π a).trans ?_
    let A := π.app (ULiftHom.objDown x.left).1 (ULiftHom.objDown x.left).2
    change Arrow.mk (A.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) = _
    rw [hZero]
    change Arrow.mk (A.map (𝟙 0)) = _
    rw [A.map_id, firstTag_obj_eq]
  have haa : Arrow.mk ((firstTag π).map aa) = Arrow.mk (𝟙 ((firstTag π).obj x.left)) := by
    dsimp only [aa]
    rw [Functor.map_comp, eqToHom_map, arrowMk_comp_eqToHom]
    exact ha
  have hv : (firstTag π).map aa = eqToHom hTag := by
    obtain ⟨_, _, he⟩ := (Arrow.mk_eq_mk_iff _ _).mp haa
    simpa using he
  exact StructuredArrow.mk (CostructuredArrow.homMk aa (by rw [hv]; exact hLab))

theorem firstCommaZeroLift_index :
    firstCommaIndex π b (firstCommaZeroLift π b t θ h hZero hLabel) = θ := by
  apply Quiver.Hom.op_inj
  change (simplexDimension K).map (simplexElemArrow θ h ≫ eqToHom (firstCommaFunctor_left π b t).symm) ≫
    (firstCommaDimension π b).hom.app t = θ.op
  rw [Functor.map_comp, eqToHom_map, Category.assoc]
  simp only [firstCommaDimension, eqToIso.hom, eqToHom_app, eqToHom_trans]
  change θ.op ≫ eqToHom _ = θ.op
  simp

end
end StableAdams.EvenPicardSpectrum.MayRectification
