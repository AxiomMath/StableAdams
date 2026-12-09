module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Elements
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Bar
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Elements
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar
open WalkingParallelPair

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

open private kept_hom_subsingleton from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Elements

variable {X Y : Pointed.{u}} (a b : X ⟶ Y)

abbrev DegreeIndex := AsSmall.{u} WalkingParallelPair

abbrev largeDegreePairTypes := (AsSmall.down : DegreeIndex.{u} ⥤ WalkingParallelPair) ⋙ degreePairTypes a b

private abbrev dropIndex : (largeDegreePairTypes a b).Elements ⥤ degreePairElements a b :=
  Functor.Elements.precomp AsSmall.down (degreePairTypes a b)

private abbrev liftIndex : degreePairElements a b ⥤ (largeDegreePairTypes a b).Elements :=
  Functor.Elements.precomp AsSmall.up (largeDegreePairTypes a b)

private abbrev degreeElementsToKept (h : PairImagesDisjoint a b) :
    (largeDegreePairTypes a b).Elements ⥤ AsSmall.{u} (keptElements a b) :=
  dropIndex a b ⋙ collapseDegreePairBasepoint a b h ⋙ AsSmall.up

private abbrev keptToDegreeElements :
    AsSmall.{u} (keptElements a b) ⥤ (largeDegreePairTypes a b).Elements :=
  AsSmall.down ⋙ ObjectProperty.ι (keepElement a b) ⋙ liftIndex a b

private theorem smallKept_hom_subsingleton (h : PairImagesDisjoint a b)
    (e e' : AsSmall.{u} (keptElements a b)) : Subsingleton (e ⟶ e') := by
  change Subsingleton (ULift.{u} (AsSmall.down.obj e ⟶ AsSmall.down.obj e'))
  let _ := kept_hom_subsingleton a b h (AsSmall.down.obj e) (AsSmall.down.obj e')
  infer_instance

private theorem keptToDegreeElements_comp (h : PairImagesDisjoint a b) :
    keptToDegreeElements a b ⋙ degreeElementsToKept a b h = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun e => ?_) (fun e e' f => ?_)
  · exact congrArg AsSmall.up.obj
      (collapseDegreePairBasepoint_obj_kept a b h (AsSmall.down.obj e))
  · exact (smallKept_hom_subsingleton a b h _ _).elim _ _

private def pointedLabel (i : WalkingParallelPair) : (degreePairTypes a b).obj i :=
  match i with
  | .zero => X.point
  | .one => Y.point

private theorem degreeLabel_eq_point (h : PairImagesDisjoint a b) (e : degreePairElements a b) :
    degreeElementLabel a b h e = Sum.inl X.point ↔ e.2 = pointedLabel a b e.1 := by
  obtain @⟨i, y⟩ := e
  cases i with
  | zero => exact Sum.inl.inj_iff
  | one =>
    change (degreeCoequalizerProjection a b h).toFun y = Sum.inl X.point ↔ y = Y.point
    rw [degreeCoequalizerProjection_eq_inl_iff]
    rw [a.map_point, b.map_point, or_self]
    exact eq_comm

private theorem keep_of_nonpoint (h : PairImagesDisjoint a b)
    (e : degreePairElements a b) (he : degreeElementLabel a b h e ≠ Sum.inl X.point) :
    keepElement a b e := by
  obtain @⟨i, y⟩ := e
  cases i with
  | zero =>
    intro hy
    exact he (congrArg Sum.inl hy)
  | one => trivial

private theorem chain_label_eq (h : PairImagesDisjoint a b) {n : ℕ}
    (c : ComposableArrows (largeDegreePairTypes a b).Elements n) (k : Fin (n + 1)) :
    degreeElementLabel a b h ((dropIndex a b).obj (c.obj 0)) =
      degreeElementLabel a b h ((dropIndex a b).obj (c.obj k)) :=
  degreeElementLabel_hom a b h ((dropIndex a b).map (c.map (homOfLE (Fin.zero_le k))))

private theorem collapse_chain_point (h : PairImagesDisjoint a b) {n : ℕ}
    (c : ComposableArrows (largeDegreePairTypes a b).Elements n)
    (hc : degreeElementLabel a b h ((dropIndex a b).obj (c.obj 0)) = Sum.inl X.point) :
    c ⋙ degreeElementsToKept a b h =
      (Functor.const _).obj (AsSmall.up.obj (keptBasepoint a b)) := by
  refine CategoryTheory.Functor.ext (fun k => ?_) (fun _ _ _ => ?_)
  · exact congrArg AsSmall.up.obj (collapseDegreePairBasepoint_obj_point a b h
      ((chain_label_eq a b h c k).symm.trans hc))
  · exact (smallKept_hom_subsingleton a b h _ _).elim _ _

private theorem collapse_chain_nonpoint (h : PairImagesDisjoint a b) {n : ℕ}
    (c : ComposableArrows (largeDegreePairTypes a b).Elements n)
    (hc : degreeElementLabel a b h ((dropIndex a b).obj (c.obj 0)) ≠ Sum.inl X.point) :
    (c ⋙ degreeElementsToKept a b h) ⋙ keptToDegreeElements a b = c := by
  let d : ComposableArrows (keptElements a b) n :=
    ObjectProperty.lift (keepElement a b) (c ⋙ dropIndex a b) (fun k =>
      keep_of_nonpoint a b h _ ((chain_label_eq a b h c k) ▸ hc))
  let e : ComposableArrows (AsSmall.{u} (keptElements a b)) n := d ⋙ AsSmall.up
  have eq : e ⋙ keptToDegreeElements a b = c := rfl
  calc
    _ = (e ⋙ keptToDegreeElements a b) ⋙ degreeElementsToKept a b h ⋙ keptToDegreeElements a b :=
      congrArg (fun g => g ⋙ degreeElementsToKept a b h ⋙ keptToDegreeElements a b) eq.symm
    _ = e ⋙ (keptToDegreeElements a b ⋙ degreeElementsToKept a b h) ⋙ keptToDegreeElements a b := rfl
    _ = c := by rw [keptToDegreeElements_comp, Functor.id_comp, eq]

private theorem degreePair_map_point {i j : WalkingParallelPair} (f : i ⟶ j) :
    (degreePairTypes a b).map f (pointedLabel a b i) = pointedLabel a b j := by
  change WalkingParallelPairHom i j at f
  cases f with
  | id i => exact CategoryTheory.Functor.map_id_apply _ i _
  | left => exact a.map_point
  | right => exact b.map_point

variable (v : SimplexCategoryᵒᵖ)

private def pointSimplex (m : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

private theorem pointSimplex_eq (m : SimplexCategoryᵒᵖ) (x y : (Δ[0] : SSet.{u}).obj m) : x = y := by
  obtain ⟨⟨n⟩⟩ := m
  exact SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private abbrev degreePoints : DegreeIndex.{u} ⥤ Type u :=
  (Functor.const _).obj ((Δ[0] : SSet.{u}).obj v)

private def degreeSectionNat : degreePoints.{u} v ⟶ largeDegreePairTypes a b where
  app i := TypeCat.ofHom (fun _ => pointedLabel a b (AsSmall.down.obj i))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (fun _ =>
    (degreePair_map_point a b (AsSmall.down.map f)).symm)

abbrev twoArrowDegreeSection : barD (degreePoints.{u} v) ⟶ barD (largeDegreePairTypes a b) :=
  barDMap (degreeSectionNat a b v)

/-- Collapse all simplices of the basepoint bar in a fixed coefficient degree. -/
abbrev twoArrowReducedDegree : SSet.{u} :=
  pushout (twoArrowDegreeSection a b v) (toPt _)

private def degreeBaseVertex (e : AsSmall.{u} (keptElements a b)) :
    (Δ[0] : SSet.{u}) ⟶ nerve (AsSmall.{u} (keptElements a b)) where
  app _ := TypeCat.ofHom (fun _ => (Functor.const _).obj e)
  naturality _ _ _ := rfl

private abbrev degreePointToKept :=
  degreeBaseVertex a b (AsSmall.up.obj (keptBasepoint a b))

private abbrev rowToKept (h : PairImagesDisjoint a b) :
    barD (largeDegreePairTypes a b) ⟶ nerve (AsSmall.{u} (keptElements a b)) :=
  inv (elToBar (largeDegreePairTypes a b)) ≫ nerveMap (degreeElementsToKept a b h)

private theorem rowToKept_el (h : PairImagesDisjoint a b) (m : SimplexCategoryᵒᵖ)
    (c : (nerve (largeDegreePairTypes a b).Elements).obj m) :
    (rowToKept a b h).app m ((elToBar (largeDegreePairTypes a b)).app m c) =
      c ⋙ degreeElementsToKept a b h := by
  have sq : elToBar (largeDegreePairTypes a b) ≫ rowToKept a b h =
      nerveMap (degreeElementsToKept a b h) := by
    simp only [rowToKept, IsIso.hom_inv_id_assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app sq m) c

private theorem elToBar_chain_apply (m : SimplexCategoryᵒᵖ)
    (x : (barD (largeDegreePairTypes a b)).obj m) :
    (elToBar (largeDegreePairTypes a b)).app m
      (barToElChain (largeDegreePairTypes a b) x.1 x.2) = x := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (largeDegreePairTypes a b).map (x.1.map (homOfLE (Fin.zero_le 0))) x.2 = x.2
  rw [show homOfLE (Fin.zero_le (0 : Fin (m.unop.len + 1))) = 𝟙 _ from Subsingleton.elim _ _,
    x.1.map_id, CategoryTheory.Functor.map_id_apply]

private theorem label_chain_eq (m : SimplexCategoryᵒᵖ)
    (x : (barD (largeDegreePairTypes a b)).obj m) :
    (barToElChain (largeDegreePairTypes a b) x.1 x.2).obj 0 =
      (largeDegreePairTypes a b).elementsMk (x.1.obj 0) x.2 := by
  refine congrArg ((largeDegreePairTypes a b).elementsMk (x.1.obj 0)) ?_
  change (largeDegreePairTypes a b).map (x.1.map (homOfLE (Fin.zero_le 0))) x.2 = x.2
  rw [show homOfLE (Fin.zero_le (0 : Fin (m.unop.len + 1))) = 𝟙 _ from Subsingleton.elim _ _,
    x.1.map_id, CategoryTheory.Functor.map_id_apply]

private theorem rowToKept_section (h : PairImagesDisjoint a b) :
    twoArrowDegreeSection a b v ≫ rowToKept a b h = toPt _ ≫ degreePointToKept a b := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  let y := (twoArrowDegreeSection a b v).app m x
  let c := barToElChain (largeDegreePairTypes a b) y.1 y.2
  change (rowToKept a b h).app m y = (Functor.const _).obj (AsSmall.up.obj (keptBasepoint a b))
  rw [← elToBar_chain_apply a b m y, rowToKept_el]
  apply collapse_chain_point
  change degreeElementLabel a b h ((dropIndex a b).obj (c.obj 0)) = _
  rw [label_chain_eq a b m y]
  exact (degreeLabel_eq_point a b h _).mpr rfl

private def reducedDegreeToKept (h : PairImagesDisjoint a b) :
    twoArrowReducedDegree a b v ⟶ nerve (AsSmall.{u} (keptElements a b)) :=
  pushout.desc (rowToKept a b h) (degreePointToKept a b) (rowToKept_section a b v h)

private abbrev keptToReducedDegree :
    nerve (AsSmall.{u} (keptElements a b)) ⟶ twoArrowReducedDegree a b v :=
  nerveMap (keptToDegreeElements a b) ≫ elToBar (largeDegreePairTypes a b) ≫
    pushout.inl (twoArrowDegreeSection a b v) (toPt _)

private theorem keptToReducedDegree_toKept (h : PairImagesDisjoint a b) :
    keptToReducedDegree a b v ≫ reducedDegreeToKept a b v h = 𝟙 _ := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun c => ?_)
  have e : (elToBar (largeDegreePairTypes a b) ≫
       pushout.inl (twoArrowDegreeSection a b v) (toPt _) ≫ reducedDegreeToKept a b v h) =
      elToBar (largeDegreePairTypes a b) ≫ rowToKept a b h := by
    rw [reducedDegreeToKept, pushout.inl_desc]
  change ((elToBar (largeDegreePairTypes a b) ≫
      pushout.inl (twoArrowDegreeSection a b v) (toPt _) ≫ reducedDegreeToKept a b v h).app m)
      (c ⋙ keptToDegreeElements a b) = c
  rw [e]
  change (rowToKept a b h).app m
    ((elToBar (largeDegreePairTypes a b)).app m (c ⋙ keptToDegreeElements a b)) = c
  rw [rowToKept_el]
  change c ⋙ keptToDegreeElements a b ⋙ degreeElementsToKept a b h = c
  rw [keptToDegreeElements_comp]
  rfl

private abbrev quotientIn :=
  pushout.inl (twoArrowDegreeSection a b v) (toPt _)

private abbrev quotientPoint :=
  pushout.inr (twoArrowDegreeSection a b v) (toPt _)

private theorem quotientIn_point (m : SimplexCategoryᵒᵖ)
    (x : (barD (largeDegreePairTypes a b)).obj m)
    (hx : x.2 = pointedLabel a b (AsSmall.down.obj (x.1.obj 0))) :
    (quotientIn a b v).app m x = (quotientPoint a b v).app m (pointSimplex m) := by
  let base : (barD (degreePoints.{u} v)).obj m := ⟨x.1, pointSimplex v⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pushout.condition (f := twoArrowDegreeSection a b v) (g := toPt _)) m) base
  have e : (twoArrowDegreeSection a b v).app m base = x :=
    Sigma.ext rfl (heq_of_eq hx.symm)
  change (quotientIn a b v).app m ((twoArrowDegreeSection a b v).app m base) =
    (quotientPoint a b v).app m ((toPt _).app m base) at h
  rw [e] at h
  exact h.trans (congrArg ((quotientPoint a b v).app m)
    (pointSimplex_eq m _ _))

private theorem pointToKept_toReduced :
    degreePointToKept a b ≫ keptToReducedDegree a b v = quotientPoint a b v := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  let z := (degreePointToKept a b).app m x
  let y := (elToBar (largeDegreePairTypes a b)).app m (z ⋙ keptToDegreeElements a b)
  change (quotientIn a b v).app m y = (quotientPoint a b v).app m x
  exact (quotientIn_point a b v m y rfl).trans
    (congrArg ((quotientPoint a b v).app m)
      (pointSimplex_eq m _ _))

private theorem reducedDegreeToKept_toReduced (h : PairImagesDisjoint a b) :
    reducedDegreeToKept a b v h ≫ keptToReducedDegree a b v = 𝟙 _ := by
  apply pushout.hom_ext
  · rw [reducedDegreeToKept, pushout.inl_desc_assoc, Category.comp_id]
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    let c := barToElChain (largeDegreePairTypes a b) x.1 x.2
    have ec : (elToBar (largeDegreePairTypes a b)).app m c = x := elToBar_chain_apply a b m x
    have er : (rowToKept a b h).app m x = c ⋙ degreeElementsToKept a b h := by
      rw [← ec, rowToKept_el]
    change (keptToReducedDegree a b v).app m ((rowToKept a b h).app m x) = (quotientIn a b v).app m x
    rw [er]
    by_cases hc : degreeElementLabel a b h ((dropIndex a b).obj (c.obj 0)) = Sum.inl X.point
    · have hx : x.2 = pointedLabel a b (AsSmall.down.obj (x.1.obj 0)) := by
        have e := (degreeLabel_eq_point a b h _).mp hc
        rw [label_chain_eq a b m x] at e
        exact e
      rw [collapse_chain_point a b h c hc, quotientIn_point a b v m x hx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (pointToKept_toReduced a b v) m)
        (pointSimplex m)
    · change (quotientIn a b v).app m ((elToBar (largeDegreePairTypes a b)).app m
        ((c ⋙ degreeElementsToKept a b h) ⋙ keptToDegreeElements a b)) = (quotientIn a b v).app m x
      rw [collapse_chain_nonpoint a b h c hc, ec]
  · rw [reducedDegreeToKept, pushout.inr_desc_assoc, Category.comp_id]
    exact pointToKept_toReduced a b v

/-- In each coefficient degree, the actual quotient of the discrete bar
by its full basepoint bar is the nerve of the retained degree category. -/
def twoArrowReducedDegreeIso (h : PairImagesDisjoint a b) :
    twoArrowReducedDegree a b v ≅ nerve (AsSmall.{u} (keptElements a b)) where
  hom := reducedDegreeToKept a b v h
  inv := keptToReducedDegree a b v
  hom_inv_id := reducedDegreeToKept_toReduced a b v h
  inv_hom_id := keptToReducedDegree_toKept a b v h

def twoArrowReducedDegreeAug (h : PairImagesDisjoint a b) :
    twoArrowReducedDegree a b v ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (X ⊕ OutsidePairImages a b) :=
  (twoArrowReducedDegreeIso a b v h).hom ≫ nerveMap (keptLabelSmall a b h) ≫
    (StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction.nDiscIso _).hom

theorem twoArrowReducedDegreeAug_weak (h : PairImagesDisjoint a b) :
    SSetW.IsWeakEquivalence (twoArrowReducedDegreeAug a b v h) :=
  (SSetW.isWeakEquivalence_of_isIso _).comp
    ((keptLabelNerve_weak a b h).comp (SSetW.isWeakEquivalence_of_isIso _))

private theorem collapse_label (h : PairImagesDisjoint a b) (e : degreePairElements a b) :
    degreeElementLabel a b h ((collapseDegreePairBasepoint a b h).obj e).obj =
      degreeElementLabel a b h e := by
  by_cases he : degreeElementLabel a b h e = Sum.inl X.point
  · rw [collapseDegreePairBasepoint_obj_point a b h he, he]
    exact (degreeCoequalizerProjection a b h).map_point
  · rw [collapseDegreePairBasepoint_obj_nonpoint a b h he]

/-- On a bar simplex the augmentation reads the label of its first element. -/
theorem twoArrowReducedDegreeAug_cell (h : PairImagesDisjoint a b) (m : SimplexCategoryᵒᵖ)
    (x : (barD (largeDegreePairTypes a b)).obj m) :
    (twoArrowReducedDegreeAug a b v h).app m ((quotientIn a b v).app m x) =
      degreeElementLabel a b h
        ((dropIndex a b).obj ((largeDegreePairTypes a b).elementsMk (x.1.obj 0) x.2)) := by
  have e : quotientIn a b v ≫ (twoArrowReducedDegreeIso a b v h).hom = rowToKept a b h :=
    pushout.inl_desc _ _ _
  let c := barToElChain (largeDegreePairTypes a b) x.1 x.2
  have er : (rowToKept a b h).app m x = c ⋙ degreeElementsToKept a b h := by
    rw [← elToBar_chain_apply a b m x, rowToKept_el]
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e m) x
  change ((twoArrowReducedDegreeIso a b v h).hom.app m) ((quotientIn a b v).app m x) = _ at e'
  unfold twoArrowReducedDegreeAug
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [e', er]
  change degreeElementLabel a b h
      ((collapseDegreePairBasepoint a b h).obj ((dropIndex a b).obj (c.obj 0))).obj = _
  rw [collapse_label, label_chain_eq a b m x]

theorem twoArrowReducedDegreeAug_point (h : PairImagesDisjoint a b) (m : SimplexCategoryᵒᵖ)
    (x : (Δ[0] : SSet.{u}).obj m) :
    (twoArrowReducedDegreeAug a b v h).app m ((quotientPoint a b v).app m x) = Sum.inl X.point := by
  have e : quotientPoint a b v ≫ (twoArrowReducedDegreeIso a b v h).hom = degreePointToKept a b :=
    pushout.inr_desc _ _ _
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e m) x
  change ((twoArrowReducedDegreeIso a b v h).hom.app m) ((quotientPoint a b v).app m x) = _ at e'
  unfold twoArrowReducedDegreeAug
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [e']
  exact (degreeCoequalizerProjection a b h).map_point

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
