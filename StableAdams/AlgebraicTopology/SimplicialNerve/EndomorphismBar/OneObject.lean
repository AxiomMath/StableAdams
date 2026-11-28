module

public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.ClassifyingMap
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.DerivedUnit
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.BarConstruction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)

/-- The single object carrying the original enriched endomorphisms of `Y`. -/
def EndObj (_ : O) := PUnit.{u + 1}

instance : EnrichedCategory SSet.{u} (EndObj Y) where
  Hom _ _ := Hm Y Y
  id _ := eId SSet.{u} Y
  comp _ _ _ := eComp SSet.{u} Y Y Y
  id_comp _ _ := e_id_comp SSet.{u} Y Y
  comp_id _ _ := e_comp_id SSet.{u} Y Y
  assoc _ _ _ _ := e_assoc SSet.{u} Y Y Y Y

abbrev EndCat := ForgetEnrichment SSet.{u} (EndObj Y)

abbrev endObj : EndCat Y := ForgetEnrichment.of SSet.{u} (show EndObj Y from PUnit.unit)

instance : Subsingleton (EndCat Y) := inferInstanceAs (Subsingleton PUnit.{u + 1})

private instance (q : ℕ) : Subsingleton (Deg (EndCat Y) q) :=
  inferInstanceAs (Subsingleton (EndCat Y))

/-- Read a string of the original endomorphisms as a string in the
degreewise one-object category. -/
def endString {q r : ℕ} (a : (AStr (cst Y r)) _⦋q⦌) :
    ComposableArrows (Deg (EndCat Y) q) r :=
  ComposableArrows.mkOfObjOfMapSucc (fun _ => toDeg q (endObj Y)) a

theorem endString_succ {q r : ℕ} (a : (AStr (cst Y r)) _⦋q⦌) (i : ℕ) (hi : i < r) :
    ((endString Y a).map' i (i + 1) : (Hm Y Y) _⦋q⦌) = a ⟨i, hi⟩ :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => toDeg q (endObj Y)) a i hi

private def forgetToLvl (q : ℕ) : Deg (EndCat Y) q ⥤ Lvl O q where
  obj _ := ⟨Y⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem forgetToLvl_string {q r : ℕ} (a : (AStr (cst Y r)) _⦋q⦌) :
    ((forgetToLvl Y q).mapComposableArrows r).obj (endString Y a) =
      strChain (cst Y r) a := by
  refine ComposableArrows.ext (fun _ => rfl) fun i hi => ?_
  let Z : Lvl O q := ⟨Y⟩
  change (endString Y a).map' i (i + 1) =
    (𝟙 Z) ≫ (strChain (cst Y r) a).map' i (i + 1) ≫ 𝟙 Z
  have h : (strChain (cst Y r) a).map' i (i + 1) = a ⟨i, hi⟩ :=
    ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => (⟨Y⟩ : Lvl O q)) a i hi
  exact (endString_succ Y a i hi).trans
    (h.symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

private theorem endString_map {q r : ℕ} (a : (AStr (cst Y r)) _⦋q⦌)
    {i j : Fin (r + 1)} (h : i ≤ j) :
    (endString Y a).map (homOfLE h) = (strChain (cst Y r) a).map (homOfLE h) := by
  have he := Functor.congr_hom (forgetToLvl_string Y a) (homOfLE h)
  let Z : Lvl O q := ⟨Y⟩
  change (endString Y a).map (homOfLE h) =
    𝟙 Z ≫ (strChain (cst Y r) a).map (homOfLE h) ≫ 𝟙 Z at he
  exact he.trans ((Category.id_comp _).trans (Category.comp_id _))

private theorem endDeg_eqToHom (q : ℕ) {x y : Deg (EndCat Y) q} (h : x = y) :
    (eqToHom h : (Hm Y Y) _⦋q⦌) = lid q Y := by
  subst h
  exact eqToHom_refl x _

theorem endString_ext {q r : ℕ} {a b : ComposableArrows (Deg (EndCat Y) q) r}
    (h : ∀ i, ∀ hi : i < r, (a.map' i (i + 1) : (Hm Y Y) _⦋q⦌) = b.map' i (i + 1)) : a = b := by
  let e : ∀ i, a.obj i = b.obj i := fun _ => Subsingleton.elim _ _
  refine ComposableArrows.ext e fun i hi => ?_
  change (a.map' i (i + 1) : (Hm Y Y) _⦋q⦌) =
    lcomp q (eqToHom (e _)) (lcomp q (b.map' i (i + 1)) (eqToHom (e _).symm))
  rw [endDeg_eqToHom, endDeg_eqToHom]
  let f : (Hm Y Y) _⦋q⦌ := b.map' i (i + 1)
  exact (h i hi).trans ((lid_comp q (lcomp q f (lid q Y))).trans (lcomp_id q f)).symm

private theorem endString_block {q r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌)
    (a : (AStr (cst Y r)) _⦋q⦌) :
    endString Y ((ABlock (cst Y r) α).app (op ⦋q⦌) a) =
      (endString Y a).whiskerLeft (SimplexCategory.toCat.map α).toFunctor := by
  apply endString_ext Y
  intro i hi
  exact (endString_succ Y ((ABlock (cst Y r) α).app (op ⦋q⦌) a) i hi).trans
    (endString_map Y a (α.toOrderHom.monotone (Fin.castSucc_le_succ ⟨i, hi⟩))).symm

private theorem endString_inner {q q' r : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌)
    (a : (AStr (cst Y r)) _⦋q⦌) :
    endString Y ((AStr (cst Y r)).map θ.op a) =
      ((opF θ).mapComposableArrows r).obj (endString Y a) := by
  apply endString_ext Y
  intro i hi
  exact (endString_succ Y ((AStr (cst Y r)).map θ.op a) i hi).trans
    (congrArg (fun f : (Hm Y Y) _⦋q⦌ => (Hm Y Y).map θ.op f)
      (endString_succ Y a i hi)).symm

/-- The actual coherent end bar is the ordinary diagonal nerve
of the one-object enriched endomorphism category. -/
def endBarToOneObjectDiag : endBar Y ⟶ diag.obj (nerveB (EndCat Y)) where
  app U := ↾fun a => endString Y (q := U.unop.len) a
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun a => by
    change endString Y (barMap Y θ.unop a) =
      ((opF θ.unop).mapComposableArrows V.unop.len).obj
        ((endString Y a).whiskerLeft (SimplexCategory.toCat.map θ.unop).toFunctor)
    exact (endString_block Y θ.unop ((AStr (cst Y U.unop.len)).map θ a)).trans
      (congrArg (fun c => c.whiskerLeft (SimplexCategory.toCat.map θ.unop).toFunctor)
        (endString_inner Y θ.unop a))

instance : IsIso (endBarToOneObjectDiag Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  rw [isIso_iff_bijective]
  refine ⟨?_, ?_⟩
  · intro a b h
    funext i
    let proj (c : ComposableArrows (Deg (EndCat Y) U.unop.len) U.unop.len) :
        (Hm Y Y) _⦋U.unop.len⦌ := c.map' i.val (i.val + 1)
    have he := congrArg proj h
    change ((endString Y a).map' i.val (i.val + 1) : (Hm Y Y) _⦋U.unop.len⦌) =
      (endString Y b).map' i.val (i.val + 1) at he
    exact (endString_succ Y a i.val i.isLt).symm.trans
      (he.trans (endString_succ Y b i.val i.isLt))
  · intro b
    let a : (endBar Y).obj U := fun i => b.map' i.val (i.val + 1)
    refine ⟨a, endString_ext Y fun i hi => ?_⟩
    exact endString_succ Y a i hi

/-- The one-object comparison, with inverse from the successor arrows. -/
def endBarIsoOneObjectDiag : endBar Y ≅ diag.obj (nerveB (EndCat Y)) :=
  asIso (endBarToOneObjectDiag Y)

/-- A one-arrow string consists of its original endomorphism. -/
def endHomIsoOneString : Hm Y Y ≅ AStr (cst Y 1) where
  hom :=
    { app := fun _ => ↾fun a _ => a
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun a => a 0
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => ?_)
    funext i
    fin_cases i
    rfl

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
