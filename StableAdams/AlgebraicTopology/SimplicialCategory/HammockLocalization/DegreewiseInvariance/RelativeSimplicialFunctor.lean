module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.DegreewiseFamily
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ProperColimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative simplicial functors and their degreewise hammock maps

Model for `degreewise-hammock-relative-homotopy-invariance`. Simplicial categories with a set of
objects: `C : Type u` with `Category.{u}` and `SimplicialCategory C` (hom simplicial sets in
`SSet.{u}`), with a degreewise marking `M : DegMarking C` (the simplicial relative category
`(C_•, U_•)`).

* `RelSF M M'`: a relative simplicial functor `(C_•, U_•) → (D_•, V_•)`: a map of objects `obj`
  and maps of hom simplicial sets `hom X Y : C(X, Y) ⟶ D(obj X, obj Y)`, preserving identities and
  composition degreewise and the markings in every degree. "On the same fixed object set,
  identity on objects" is the hypothesis that `obj` is a bijection (used in the main theorem).
* `degF F q : C_q ⥤ D_q`, a relative functor commuting strictly with every simplex operator
  (`opF_degF`);
* `HqMap F x y : (q ↦ H(C_q, U_q)(x, y)) ⟶ (q ↦ H(D_q, V_q)(F x, F y))`, the specified entrywise
  map of normalized hammocks (`HammockColumnNormalization.Hammock.homMap` in every degree);
* `degAMap F w x y`: the entrywise map of fixed-word nerves `N Z_w(C_q, U_q; x, y)`, natural in
  the word (`Pmap`);
* `weak_HqMap_of_fixedWord`: if every fixed-word diagonal map is weak, so is the diagonal of
  `HqMap` (proper-word colimit invariance plus the normalization isomorphisms
  `SignedWordHammockColimit.WordFamily.diagColimIso`).
-/

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordFamily

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]
  {D : Type u} [Category.{u} D] [SimplicialCategory D]

/-- **A relative simplicial functor** `(C_•, U_•) → (D_•, V_•)`. -/
structure RelSF (M : DegMarking C) (M' : DegMarking D) where
  /-- The map of objects. -/
  obj : C → D
  /-- The maps of hom simplicial sets. -/
  hom : ∀ X Y : C, sHom X Y ⟶ sHom (obj X) (obj Y)
  /-- Identities are preserved in every degree. -/
  map_id : ∀ (q : ℕ) (X : C), ((hom X X).app (op ⦋q⦌) (𝟙 (toDeg q X)) :
    toDeg q (obj X) ⟶ toDeg q (obj X)) = 𝟙 (toDeg q (obj X))
  /-- Composition is preserved in every degree. -/
  map_comp : ∀ (q : ℕ) {X Y Z : C} (f : toDeg q X ⟶ toDeg q Y) (g : toDeg q Y ⟶ toDeg q Z),
    (hom X Z).app (op ⦋q⦌) (f ≫ g : toDeg q X ⟶ toDeg q Z) =
      (((hom X Y).app (op ⦋q⦌) f : toDeg q (obj X) ⟶ toDeg q (obj Y)) ≫
        ((hom Y Z).app (op ⦋q⦌) g : toDeg q (obj Y) ⟶ toDeg q (obj Z)) :
          toDeg q (obj X) ⟶ toDeg q (obj Z))
  /-- The markings are preserved in every degree. -/
  rel : ∀ (q : ℕ) {X Y : C} (f : toDeg q X ⟶ toDeg q Y), M.U q f →
    M'.U q ((hom X Y).app (op ⦋q⦌) f : toDeg q (obj X) ⟶ toDeg q (obj Y))

variable {M : DegMarking C} {M' : DegMarking D} (F : RelSF M M')

/-- The degree-`q` relative functor `C_q ⥤ D_q`. -/
def degF (q : ℕ) : Deg C q ⥤ Deg D q where
  obj X := toDeg q (F.obj X)
  map {X Y} f := (F.hom X Y).app (op ⦋q⦌) f
  map_id X := F.map_id q X
  map_comp f g := F.map_comp q f g

lemma degF_rel (q : ℕ) : M.U q ≤ (M'.U q).inverseImage (degF F q) := fun _ _ f h => F.rel q f h

/-- **`F` commutes with every simplex operator.** -/
lemma opF_degF {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    opF θ ⋙ degF F p = degF F q ⋙ opF θ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  exact ConcreteCategory.congr_hom ((F.hom X Y).naturality θ.op) f

/-! ### The entrywise map of degreewise normalized hammocks -/

/-- **The specified entrywise map** `H(C_q, U_q)(x, y) ⟶ H(D_q, V_q)(F x, F y)`, natural in `q`. -/
noncomputable def HqMap (x y : C) : Hq M x y ⟶ Hq M' (F.obj x) (F.obj y) where
  app q := homMap (degF F q.unop.len) (degF_rel F _) (toDeg q.unop.len x) (toDeg q.unop.len y)
  naturality {q q'} θ := by
    ext n w
    apply eq_of_heq
    exact (heq_of_eq (RWord.map_map (F := opF θ.unop) (G := degF F q'.unop.len)
      (hF := M.compat θ.unop) (hG := degF_rel F _) w).symm).trans
      ((RWord_map_congr (opF_degF F θ.unop) _ _ w).trans
        (heq_of_eq (RWord.map_map (F := degF F q.unop.len) (G := opF θ.unop)
          (hF := degF_rel F _) (hG := M'.compat θ.unop) w)))

/-! ### The entrywise maps of fixed-word nerves -/

/-- The entrywise map of degreewise fixed-word nerves. -/
noncomputable def degAMap (w : SWord) (x y : C) : degA M w x y ⟶ degA M' w (F.obj x) (F.obj y) where
  app q := nerveMap (relMap (M'.U q.unop.len) (degF F q.unop.len) (degF_rel F _) w
    (toDeg q.unop.len x) (toDeg q.unop.len y))
  naturality {q q'} θ := by
    change nerveMap _ ≫ nerveMap _ = nerveMap _ ≫ nerveMap _
    have h := relMap_congr (M'.U q'.unop.len) (opF_degF F θ.unop)
      (fun _ _ f h => degF_rel F _ _ (M.compat θ.unop f h))
      (fun _ _ f h => M'.compat θ.unop _ (degF_rel F _ f h)) w (toDeg q.unop.len x)
      (toDeg q.unop.len y)
    exact congrArg nerveMap (eq_of_heq h)

/-- **The fixed-word maps are natural in the word.** -/
noncomputable def Pmap (x y : C) : P M x y ⟶ P M' (F.obj x) (F.obj y) where
  app w := Bisimplicial.diag.map (degAMap F w x y)
  naturality {a b} α := by
    have h : (degAFunctor M x y).map α ≫ degAMap F b x y =
        degAMap F a x y ≫ (degAFunctor M' (F.obj x) (F.obj y)).map α := by
      refine NatTrans.ext (funext fun q => ?_)
      exact congrArg nerveMap (wordMap_relMap (M'.U q.unop.len) (degF F q.unop.len)
        (degF_rel F _) α (toDeg q.unop.len x) (toDeg q.unop.len y))
    exact (Bisimplicial.diag.map_comp _ _).symm.trans
      ((congrArg Bisimplicial.diag.map h).trans (Bisimplicial.diag.map_comp _ _))

lemma famι_HqMap (w : SWordCat) (x y : C) :
    famι M x y w ≫ HqMap F x y = degAMap F w x y ≫ famι M' (F.obj x) (F.obj y) w := by
  refine NatTrans.ext (funext fun q => ?_)
  ext n c
  exact (normMap_relMap (M'.U q.unop.len) (degF F q.unop.len) (degF_rel F _) n c).symm

/-- The colimit map of `Pmap` is the diagonal of `HqMap` under the normalization isomorphisms. -/
lemma colimMap_Pmap (x y : C) :
    colimMap (Pmap F x y) ≫ (diagColimIso M' (F.obj x) (F.obj y)).hom =
      (diagColimIso M x y).hom ≫ Bisimplicial.diag.map (HqMap F x y) := by
  refine colimit.hom_ext fun w => ?_
  rw [ι_colimMap_assoc]
  unfold diagColimIso
  erw [colimit.comp_coconePointUniqueUpToIso_hom, colimit.comp_coconePointUniqueUpToIso_hom_assoc]
  change Bisimplicial.diag.map (degAMap F w x y) ≫ Bisimplicial.diag.map (famι M' _ _ w) =
    Bisimplicial.diag.map (famι M x y w) ≫ Bisimplicial.diag.map (HqMap F x y)
  rw [← Bisimplicial.diag.map_comp, ← Bisimplicial.diag.map_comp, famι_HqMap]

/-- **Reduction to fixed words**: if every fixed-word diagonal map is weak, the diagonal of the
specified entrywise map `HqMap` is weak. -/
theorem weak_HqMap_of_fixedWord (x y : C)
    (h : ∀ w : SWord, SSetW.IsWeakEquivalence (Bisimplicial.diag.map (degAMap F w x y))) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (HqMap F x y)) := by
  have hc : SSetW.IsWeakEquivalence (colimMap (Pmap F x y)) :=
    ReducedSuspensionCWStructure.SignedWord.isWeakEquivalence_colimMap_of_isProper (isProper_diag M x y)
      (isProper_diag M' _ _) _ h
  have e : Bisimplicial.diag.map (HqMap F x y) = (diagColimIso M x y).inv ≫
      colimMap (Pmap F x y) ≫ (diagColimIso M' (F.obj x) (F.obj y)).hom := by
    rw [colimMap_Pmap, Iso.inv_hom_id_assoc]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    (hc.comp (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
