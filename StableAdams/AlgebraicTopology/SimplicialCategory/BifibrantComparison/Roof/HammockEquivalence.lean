module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.WordNormalization
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InsertionFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The restricted hammocks and the retained roofs are equivalent

The retained roof category
`Z_q(X, Y)` is `StrictSequentialSpectrumModel.RoofConv.Roof (TFc M) (TCc M)
X Y q`; the restricted `- + -` hammocks are `RestrictedEndRoofComparison.REnd.ZH q X Y`, read as roofs by
`RoofWordNormalization.RoofNorm.Phi13`. Here:

* `toRR : Roof ⥤ RRoof` (the same roof, regarded as a restricted roof of `RestrictedEndRoofComparison.REnd`);
* `Psi13 = toRR ⋙ Psiz : Roof ⥤ ZH` writes a retained roof as a restricted hammock;
* `eps13 : Phi13 ⋙ Psi13 ⟶ 𝟭` (the `eqToHom` comparison `RestrictedEndRoofComparison.REnd.epsz`) and
  `eta13 : Psi13 ⋙ Phi13 ⟶ 𝟭` (identity vertical maps);
* hence `N(Phi13)` has the inverse `N(Psi13)` up to finite zigzags of actual simplicial homotopies
  and is a weak equivalence (`weak_Phi13`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.RoofEq

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv
  StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {q : ℕ} {X Y : McfS M}

/-- A retained roof as a restricted roof. -/
def toRRObj (R : Roof (TFc M) (TCc M) X Y q) : RRoof q X.obj Y.obj :=
  ⟨{ U := R.U.obj.left.obj
     V := R.V.obj.right.obj
     hU := R.U.obj.left.property
     hV := R.V.obj.right.property
     a := R.U.obj.hom.hom
     ha := R.U.property.2
     f := R.f
     b := R.V.obj.hom.hom
     hb := R.V.property.2 }, ⟨R.U.property, R.V.property⟩⟩

variable (q X Y) in
/-- **`toRR : Roof ⥤ RRoof`.** -/
def toRR : Roof (TFc M) (TCc M) X Y q ⥤ RRoof q X.obj Y.obj where
  obj := toRRObj
  map {R R'} m := ObjectProperty.homMk
    { α := m.a.hom.left.hom
      β := m.b.hom.right.hom
      hα := SX.weak hTF m.a
      hβ := TY.weak hTC m.b
      wa := congrArg InducedCategory.Hom.hom (Over.w m.a.hom)
      wb := congrArg InducedCategory.Hom.hom (Under.w m.b.hom)
      wf := m.w.symm }
  map_id R := rfl
  map_comp m m' := rfl

variable (q X Y) in
/-- **`Psi13 : Roof ⥤ Z_q`**, a retained roof written as a restricted hammock. -/
def Psi13 : Roof (TFc M) (TCc M) X Y q ⥤ ZH q X Y := toRR q X Y ⋙ Psiz q X Y

lemma Phi13_toRR : Phi13 q X Y ⋙ toRR q X Y = Phiz q X Y := rfl

variable (q X Y) in
/-- **`Phi13 ⋙ Psi13 ⟶ 𝟭`.** -/
def eps13 : Phi13 q X Y ⋙ Psi13 q X Y ⟶ 𝟭 (ZH q X Y) := epsz q X Y

/-! ### `Psi13 ⋙ Phi13 ⟶ 𝟭` -/

/-- The hammock written from a roof. -/
abbrev hamOf (R : Roof (TFc M) (TCc M) X Y q) : WH q X Y := ((Psi13 q X Y).obj R).obj

lemma a0_hamOf (R : Roof (TFc M) (TCc M) X Y q) :
    a0 (hamOf R) = R.U.obj.hom := by
  apply StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT.degF_injective (C := McfS M) q
  refine (a0_spec (hamOf R)).2.trans ?_
  exact HammockWordSplitting.HSplit.mkPre_map_bwd (w := mpm) (ob (toRRObj R).obj) (cfR (toRRObj R).obj)
    (cbR (toRRObj R).obj) ⟨0, by decide⟩ rfl

lemma b0_hamOf (R : Roof (TFc M) (TCc M) X Y q) :
    b0 (hamOf R) = R.V.obj.hom := by
  apply StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT.degF_injective (C := McfS M) q
  refine (b0_spec (hamOf R)).2.trans ?_
  exact HammockWordSplitting.HSplit.mkPre_map_bwd (w := mpm) (ob (toRRObj R).obj) (cfR (toRRObj R).obj)
    (cbR (toRRObj R).obj) ⟨2, by decide⟩ rfl

lemma midF_hamOf (R : Roof (TFc M) (TCc M) X Y q) : midF (hamOf R) = R.f :=
  HammockWordSplitting.HSplit.mkPre_map_fwd (w := mpm) (ob (toRRObj R).obj) (cfR (toRRObj R).obj)
    (cbR (toRRObj R).obj) ⟨1, by decide⟩ rfl

/-- The comparison of a roof with its rewritten roof. -/
def eta13App (R : Roof (TFc M) (TCc M) X Y q) :
    (Psi13 q X Y ⋙ Phi13 q X Y).obj R ⟶ R where
  a := ObjectProperty.homMk (Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ R.U.obj.hom = a0 (hamOf R) ≫ eqToHom (srcE (hamOf R))
    rw [a0_hamOf]
    exact (Category.id_comp _).trans (Category.comp_id _).symm))
  b := ObjectProperty.homMk (Under.homMk (𝟙 _) (by
    change (eqToHom (tgtE (hamOf R)).symm ≫ b0 (hamOf R)) ≫ 𝟙 _ = R.V.obj.hom
    rw [b0_hamOf]
    exact (Category.comp_id _).trans (Category.id_comp _)))
  w := by
    change (degF (C := McfS M) q).map (𝟙 _) ≫ R.f =
      midF (hamOf R) ≫ (degF (C := McfS M) q).map (𝟙 _)
    rw [midF_hamOf, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id R.f).symm.trans (congrArg (R.f ≫ ·)
      ((degF (C := McfS M) q).map_id _).symm)

lemma vv_Psi13_v1 {R R' : Roof (TFc M) (TCc M) X Y q} (m : R ⟶ R') :
    vv ((Psi13 q X Y).map m).hom v1 = m.a.hom.left := by
  apply StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT.degF_injective (C := McfS M) q
  exact (vv_spec _ v1).2

lemma vv_Psi13_v2 {R R' : Roof (TFc M) (TCc M) X Y q} (m : R ⟶ R') :
    vv ((Psi13 q X Y).map m).hom v2 = m.b.hom.right := by
  apply StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT.degF_injective (C := McfS M) q
  exact (vv_spec _ v2).2

variable (q X Y) in
/-- **`Psi13 ⋙ Phi13 ⟶ 𝟭`** (identity vertical maps). -/
def eta13 : Psi13 q X Y ⋙ Phi13 q X Y ⟶ 𝟭 (Roof (TFc M) (TCc M) X Y q) where
  app := eta13App
  naturality R R' m := by
    apply Roof.hom_ext
    · rw [Roof.comp_a, Roof.comp_a]
      refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
      simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left]
      change vv ((Psi13 q X Y).map m).hom v1 ≫ 𝟙 _ = 𝟙 _ ≫ m.a.hom.left
      rw [vv_Psi13_v1]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Roof.comp_b, Roof.comp_b]
      refine ObjectProperty.hom_ext _ (Under.UnderMorphism.ext ?_)
      simp only [ObjectProperty.FullSubcategory.comp_hom, Under.comp_right]
      change vv ((Psi13 q X Y).map m).hom v2 ≫ 𝟙 _ = 𝟙 _ ≫ m.b.hom.right
      rw [vv_Psi13_v2]
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-! ### Nerves -/

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns in
/-- **`N(Phi13)` has the inverse `N(Psi13)` up to finite zigzags of actual simplicial homotopies
and is a weak equivalence.** -/
theorem phi13_zigzag :
    IsZigzagInverse (nerveMap (Phi13 q X Y)) (nerveMap (Psi13 q X Y)) ∧
      SSetW.IsWeakEquivalence (nerveMap (Phi13 q X Y)) ∧
      SSetW.IsWeakEquivalence (nerveMap (Psi13 q X Y)) :=
  weak_of_natZigzag_inverse (Relation.EqvGen.rel _ _ ⟨eps13 q X Y⟩)
    (Relation.EqvGen.rel _ _ ⟨eta13 q X Y⟩)

theorem weak_Phi13 : SSetW.IsWeakEquivalence (nerveMap (Phi13 q X Y)) :=
  phi13_zigzag.2.1

end StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.RoofEq
