module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Cocartesian
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.RelativeCoreLift
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.PresentationMap
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianFibration
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.SlotInvertible
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.PicardGammaSpace StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem zeroSimp_eq_fiber {C : Type 1} [SmallCategory C] {Y : C ⥤ SSet.{1}}
    {b : C} (s : Simp Y 0) (y : (Y.obj b) _⦋0⦌)
    (hb : s.b = ComposableArrows.mk₀ b) (ht : HEq (topv s) y) :
    s = fiberSimp Y b y := by
  obtain ⟨base, value, compat⟩ := s
  change base = ComposableArrows.mk₀ b at hb
  subst base
  have h := eq_of_heq ht
  let z := stdSimplex.objEquiv.{1}.symm (𝟙 ⦋0⦌)
  let x := fs (Finset.univ : Finset (Fin 1)) (𝟙 ⦋0⦌) (fun _ ↦ Finset.mem_univ _)
  change (Y.map (𝟙 b)).app _ ((value Finset.univ Finset.univ_nonempty).app _ x) = y at h
  rw [Y.map_id] at h
  change (value Finset.univ Finset.univ_nonempty).app _ x = y at h
  refine Simp.ext' (Y := Y) (q := 0) ?_ ?_
  · rfl
  intro J hJ
  obtain ⟨j, hj⟩ := hJ
  have huniv : J = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ (Subsingleton.elim j i) ▸ hj
  subst J
  let e := asIso (stdSimplex.face (Finset.univ : Finset (Fin 1))).ι
  have hx : e.inv.app (op ⦋0⦌) z = x := by
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) z
  apply (cancel_epi e.inv).1
  apply SSet.yonedaEquiv.injective
  change (value Finset.univ Finset.univ_nonempty).app _ (e.inv.app _ z) =
    (SSet.yonedaEquiv.symm y).app _ (e.hom.app _ (e.inv.app _ z))
  rw [hx, h, show e.hom.app (op ⦋0⦌) x = z from rfl]
  exact (SSet.yonedaEquiv.apply_symm_apply y).symm

private theorem functor_ext_fin_one {D : Type*} [Category D] (F G : Fin 1 ⥤ D)
    (h : ∀ i, F.obj i = G.obj i) : F = G := by
  refine CategoryTheory.Functor.ext h fun i j f ↦ ?_
  have hji : j = i := Subsingleton.elim _ _
  subst j
  have hf : f = 𝟙 i := Subsingleton.elim _ _
  subst f
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
  exact (eqToHom_refl _ _).symm

private theorem pushTop_zero {C : Type 1} [SmallCategory C] {F : C ⥤ Cat.{0, 1}}
    (L : LaxCone F) (b : C) :
    pushTop L (ComposableArrows.mk₀ b) = ComposableArrows.mk₀ (L.A b) := by
  apply functor_ext_fin_one
  intro i
  change (Fm F (𝟙 b)).obj (L.A b) = L.A b
  rw [Fm_id]
  rfl

private theorem spectrumOverTag_vertex {C : Type 1} [SmallCategory C]
    (T : C ⥤ CoCart.FinS.{1}) (p : ℕ) (L : LaxCone (T ⋙ pushCat.{0, 1} CofSp))
    (b : C) :
    (spectrumOverTagOfLax T p L).app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
      (fiberIncl (specY (WJp p)) (T.obj b)).app (op ⦋0⦌)
        (((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (T.obj b)).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (L.A b))) := by
  let c := ComposableArrows.mk₀ b
  let t := relNerveAlongSimp T (NF (pushCat.{0, 1} CofSp)) (laxSimp L c)
  let η := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)
  change mapY η t = fiberSimp _ _ _
  apply zeroSimp_eq_fiber
  · exact functor_ext_fin_one _ _ (fun _ ↦ rfl)
  · rw [topv_mapY]
    have htop : topv t = pushTop L c :=
      eq_of_heq ((topv_eq_ev (laxSimp L c)).trans (heq_of_eq (LVFam.ev_toSimp _ _)))
    rw [htop, pushTop_zero]
    rfl

private theorem relativeSpectrumVertex_predicate (p : ℕ) (b : CoCart.FinS.{1})
    (A : SObj CofSp (ULift.down b).n)
    (hA : ∀ i : Fin A.k, IsPicSpectrum p (A.X i))
    (x : (RelativeCore.relativeCore (pres p) : SSet.{1}) _⦋0⦌)
    (hx : x.val = (fiberIncl (specY (WJp p)) b).app (op ⦋0⦌)
      (((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app b).app (op ⦋0⦌)
        (ComposableArrows.mk₀ A))) :
    vertexPredicate (pres p) (pres_monoidal p) x := by
  rcases b with ⟨⟨n⟩⟩
  let y := (coreV (pres p) (pres_monoidal p) n (fv n (lvn p n A))).val
  have he : x = y := by
    apply Subtype.ext
    exact hx.trans (fv_val n (lvn p n A)).symm
  exact he.symm ▸ localizedFamily_vertexPredicate p n A hA

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

private theorem mayOperatorBarLaxCone_entries_isPic (p : ℕ) (h : MayOperatorBarGrothLaws X)
    (hX : IsPicSpectrum p (asCofSpectrum (PtTop.sing (commonRealPointed X 0))))
    (b : simplexCategoryOf (mayOperatorBar X)) :
    ∀ i : Fin ((mayOperatorBarLaxCone X h).A b).k,
      IsPicSpectrum p (((mayOperatorBarLaxCone X h).A b).X i) := by
  let G := mayOperatorBarGrothFunctor X h
  let T := firstTag (mayOperatorBarTag X)
  have hT : G ⋙ Grothendieck.forget (pushCat CofSp) = T := mayOperatorBarGrothFunctor_base X h
  change ∀ i : Fin ((hT ▸ laxConeOfGrothFunctor G : LaxCone (T ⋙ pushCat CofSp)).A b).k,
    IsPicSpectrum p (((hT ▸ laxConeOfGrothFunctor G : LaxCone (T ⋙ pushCat CofSp)).A b).X i)
  have aux (T' : simplexCategoryOf (mayOperatorBar X) ⥤ CoCart.FinS.{1})
      (he : G ⋙ Grothendieck.forget (pushCat CofSp) = T') :
      ∀ i : Fin ((he ▸ laxConeOfGrothFunctor G : LaxCone (T' ⋙ pushCat CofSp)).A b).k,
        IsPicSpectrum p (((he ▸ laxConeOfGrothFunctor G : LaxCone (T' ⋙ pushCat CofSp)).A b).X i) := by
    subst T'
    intro i
    change IsPicSpectrum p ((mayOperatorBarTuple X b.objDown.2).X i)
    exact powerSlotSpectrum_isPic X p _ hX _
  exact aux T hT

theorem mayOperatorBarSpectrumOverBase_vertexPredicate (p : ℕ) (h : MayOperatorBarGrothLaws X)
    (hX : IsPicSpectrum p (asCofSpectrum (PtTop.sing (commonRealPointed X 0))))
    (v : nerve (simplexCategoryOf (mayOperatorBar X)) _⦋0⦌) :
    vertexPredicate (pres p) (pres_monoidal p)
      ((relativeLift (pres p) (mayOperatorBarSpectrumOverBase X p h).left
        (mayOperatorBarSpectrumOverBase_coCartesian X p h)).app _ v) := by
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective v
  let T := firstTag (mayOperatorBarTag X)
  let L := mayOperatorBarLaxCone X h
  exact relativeSpectrumVertex_predicate p (T.obj b) (L.A b)
    (mayOperatorBarLaxCone_entries_isPic X p h hX b) _ (spectrumOverTag_vertex T p L b)

theorem spectrumOverTag_vertex_read {C : Type 1} [SmallCategory C]
    (T : C ⥤ CoCart.FinS.{1}) (p : ℕ) (L : LaxCone (T ⋙ pushCat.{0, 1} CofSp))
    (b : C) :
    (spectrumOverTagOfLax T p L).app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
      (fiberIncl (specY (WJp p)) (T.obj b)).app (op ⦋0⦌)
        (((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (T.obj b)).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (L.A b))) :=
  spectrumOverTag_vertex T p L b

end StableAdams.EvenPicardSpectrum.MayRectification
