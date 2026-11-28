module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Picard.PLocal.FlatSmashSuspensionSpectrum

@[expose] public section

/-!
# The actual edge of a family map in the original Picard fibre and its image in `HP p`

For the actual central `p`-local presentation `Pp p = PicardCore.pres p`, its fibre `F` at `⟨1⟩` and the comparison
`Φ p : h₂F ⥤ HP p` (`StableAdams.PicardCoreUnitCoordinate.Φ`, with `ΦvtxIso`):

* **`famEdge p φ`**: for every map `φ : A ⟶ B` of labelled families over `⟨1⟩`, the actual edge
  `vtx A → vtx B` of the fibre: the image of the nerve edge of `φ` under the actual source map `ℓ` of the relative
  category of families, transported along the retained `fibreIso`;
* **`Φ_map_famEdge`**: `Φ.map (cls (famEdge φ)) = (ΦvtxIso A).hom ≫ Q (fib1 φ) ≫ (ΦvtxIso B).inv`, with `Q` the
  localization of `cofLocW p`. This uses the strict source square `LocalizedFunctorJHomotopy.ell_natural`, the edge formula
  `HoLL.lam_map_Q` and the unit of `lamEquiv`. No edge is chosen.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.EvenSphere

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardCoreUnitCoordinate StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

universe u

/-- **Class congruence**: edges with the same `1`-simplex have the same class, up to the vertex equalities. -/
lemma cls_eq_of_edge {X : SSet.{u}} [X.Quasicategory] {x y x' y' : X _⦋0⦌} (e : X.Edge x y)
    (e' : X.Edge x' y') (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    cls e = eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hx) ≫ cls e' ≫
      eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hy.symm) := by
  subst hx hy
  have : e = e' := SSet.Edge.ext h
  subst this
  simp

/-- Bookkeeping: conjugation by two isomorphisms preceded by object equalities. -/
lemma conj_eqToHom_aux {C : Type*} [Category C] {P M X' X Y Y' N Q : C} (a : P = M) (b : M = X')
    (c : Q = N) (d : N = Y') (h1 : P = X') (h2 : Y' = Q) (uX : X' ≅ X) (uY : Y' ≅ Y) (f : X ⟶ Y) :
    eqToHom h1 ≫ (uX.hom ≫ f ≫ uY.inv) ≫ eqToHom h2 =
      (eqToIso a ≪≫ eqToIso b ≪≫ uX).hom ≫ f ≫ (eqToIso c ≪≫ eqToIso d ≪≫ uY).inv := by
  subst a b c d
  simp

variable (p : ℕ)

/-- **The actual edge of a family map.** -/
def famEdge {A B : SObj CofSp 1} (φ : A ⟶ B) :
    (StableAdams.PicardGammaSpace.InvertibleFiberCore.presentationFibre (Pp p)).Edge (StableAdams.AlgebraicPermutativeCategories.PicardCore.vtx p A)
      (StableAdams.AlgebraicPermutativeCategories.PicardCore.vtx p B) :=
  (nerve.edgeMk φ).map (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p) ≫
    (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).inv)

theorem famEdge_edge {A B : SObj CofSp 1} (φ : A ⟶ B) :
    (famEdge p φ).edge = (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).inv.app _
      ((StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p)).app _ (nerve.edgeMk φ).edge) := rfl

lemma mk₁_comp_fib1 {A B : SObj CofSp 1} (φ : A ⟶ B) :
    ComposableArrows.mk₁ φ ⋙ (fib1 (C := CofSp)) = ComposableArrows.mk₁ ((fib1 (C := CofSp)).map φ) :=
  ComposableArrows.ext₁ rfl rfl (by simp)

/-- The edge `gF (famEdge φ)` is the actual `ℓ`-edge of `fib1 φ` in `L(CofSp, W_{J_p})`. -/
theorem gF_famEdge {A B : SObj CofSp 1} (φ : A ⟶ B) :
    ((famEdge p φ).map (gF p)).edge =
      ((nerve.edgeMk ((fib1 (C := CofSp)).map φ)).map (StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ell (cofLocW p))).edge := by
  let x := (nerve.edgeMk φ).edge
  have h1 := congrArg (fun t => t.app (op ⦋1⦌) x)
    (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell_natural (fib1 (C := CofSp)) (fib1_rel (cofLocW p)))
  have h2 : (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.nerveF (fib1 (C := CofSp))).app (op ⦋1⦌) x =
      (nerve.edgeMk ((fib1 (C := CofSp)).map φ)).edge := mk₁_comp_fib1 φ
  have h3 : (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).hom.app _ ((StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).inv.app _
      ((StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p)).app _ x)) =
      (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p)).app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).inv_hom_id _) _
  calc ((famEdge p φ).map (gF p)).edge
      = (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.LMap (fib1 (C := CofSp)) (fib1_rel (cofLocW p))).app _
          ((StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).hom.app _ ((StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).inv.app _
            ((StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p)).app _ x))) := rfl
    _ = (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.LMap (fib1 (C := CofSp)) (fib1_rel (cofLocW p))).app _
          ((StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p)).app _ x) := by rw [h3]
    _ = (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (cofLocW p)).app _ ((StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.nerveF (fib1 (C := CofSp))).app _ x) :=
        h1.symm
    _ = _ := by rw [h2]; rfl

/-- **The image of the actual edge of a family map in `HP p`.** -/
theorem Φ_map_famEdge {A B : SObj CofSp 1} (φ : A ⟶ B) :
    (Φ p).map (cls (famEdge p φ)) =
      (ΦvtxIso p A).hom ≫ (cofLocW p).Q.map ((fib1 (C := CofSp)).map φ) ≫ (ΦvtxIso p B).inv := by
  let ψ := (fib1 (C := CofSp)).map φ
  let W := cofLocW p
  have hl := StableAdams.SmashingLocalization.HoLL.lam_map_Q W ψ
  have hc := cls_eq_of_edge ((famEdge p φ).map (gF p)) _
    ((gF_vtx p A).trans (StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ellv_eq_vt W _))
    ((gF_vtx p B).trans (StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ellv_eq_vt W _)) ((gF_famEdge p φ).trans hl.2.symm)
  erw [← hl.1] at hc
  change (StableAdams.SmashingLocalization.HoLL.lamEquiv W).inverse.map
    ((hMap (gF p)).map (cls (famEdge p φ))) = _
  rw [hMap_cls, hc]
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change _ ≫ (StableAdams.SmashingLocalization.HoLL.lamEquiv W).inverse.map
    ((StableAdams.SmashingLocalization.HoLL.lamEquiv W).functor.map (W.Q.map ψ)) ≫ _ = _
  rw [Equivalence.inv_fun_map]
  unfold ΦvtxIso
  exact conj_eqToHom_aux _ _ _ _ _ _ ((StableAdams.SmashingLocalization.HoLL.lamEquiv W).unitIso.app _).symm
    ((StableAdams.SmashingLocalization.HoLL.lamEquiv W).unitIso.app _).symm (W.Q.map ψ)

variable (P : StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh.PSpace.{0}) [T2Space P.X] [CWComplex (Set.univ : Set P.X)]

end StableAdams.ConnectiveComplexKTheory.EvenSphere
