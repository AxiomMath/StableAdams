module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of a universe-lifted simplicial set

Generic support for the larger-universe bars of `resolution-bars-and-constant-parameter-comparison`
(all indexing categories small in a chosen larger universe): for `X : SSet.{v}`,

* `stdSimplexULiftIso : stdSimplex.{v} ⋙ SSet.uliftFunctor ≅ stdSimplex.{max v w}`;
* `realULiftIso X : |ULift X| ≅ ULift |X|` (`X` is the colimit of its simplices, realization and
  both `ULift` functors preserve colimits, and the two composites agree on standard simplices);
* `wcontr_ulift`: `X` weakly contractible implies `ULift X` weakly contractible.
-/

open CategoryTheory Limits Opposite Simplicial Presheaf

universe w v

namespace StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal

/-! ### Lifting standard simplices -/

/-- `ULift Δ[n] ≅ Δ[n]` in the larger universe. -/
def stdSimplexULiftIso :
    SSet.stdSimplex.{v} ⋙ SSet.uliftFunctor.{w, v} ≅ SSet.stdSimplex.{max v w} :=
  NatIso.ofComponents
    (fun n => NatIso.ofComponents
      (fun m => (Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift.symm)).toIso)
      (fun _ => rfl))
    (fun _ => rfl)

/-- `ULift (ULift X) ≅ ULift X` for topological spaces. -/
def topULiftULift :
    TopCat.uliftFunctor.{v, 0} ⋙ TopCat.uliftFunctor.{w, v} ≅ TopCat.uliftFunctor.{max v w, 0} :=
  NatIso.ofComponents
    (fun X => TopCat.isoOfHomeo (Homeomorph.ulift.trans (Homeomorph.ulift.trans Homeomorph.ulift.symm)))
    (fun _ => rfl)

/-- On standard simplices: `|ULift Δ[n]| ≅ ULift |Δ[n]|`, naturally in `n`. -/
noncomputable def simplexIso :
    SSet.stdSimplex.{v} ⋙ SSet.uliftFunctor.{w, v} ⋙ SSet.toTop.{max v w} ≅
      SSet.stdSimplex.{v} ⋙ SSet.toTop.{v} ⋙ TopCat.uliftFunctor.{w, v} :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight stdSimplexULiftIso _ ≪≫
    SSet.toTopSimplex ≪≫
    (Functor.isoWhiskerLeft SimplexCategory.toTop₀ topULiftULift.symm ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    Functor.isoWhiskerRight SSet.toTopSimplex.symm _ ≪≫ Functor.associator _ _ _

/-! ### The realization of `ULift X` -/

section Real

variable (X : SSet.{v})

/-- The diagram of simplices of `X`, lifted and realized. -/
noncomputable abbrev D₁ := functorToRepresentables.{v} X ⋙ SSet.uliftFunctor.{w, v} ⋙ SSet.toTop.{max v w}

/-- The diagram of simplices of `X`, realized and lifted. -/
noncomputable abbrev D₂ := functorToRepresentables.{v} X ⋙ SSet.toTop.{v} ⋙ TopCat.uliftFunctor.{w, v}

/-- The two diagrams agree. -/
noncomputable def dIso : D₁.{w, v} X ≅ D₂.{w, v} X :=
  Functor.isoWhiskerLeft (CategoryOfElements.π X).leftOp simplexIso

instance : PreservesColimitsOfSize.{0, v} (SSet.uliftFunctor.{w, v}) := by
  unfold SSet.uliftFunctor
  infer_instance

/-- `|ULift X|` is the colimit of `D₁`. -/
noncomputable def isColimit₁ :
    IsColimit (SSet.toTop.{max v w}.mapCocone
      (SSet.uliftFunctor.{w, v}.mapCocone (coconeOfRepresentable.{v} X))) :=
  isColimitOfPreserves _ (isColimitOfPreserves _ (colimitOfRepresentable.{v} X))

/-- `ULift |X|` is the colimit of `D₂`. -/
noncomputable def isColimit₂ :
    IsColimit (TopCat.uliftFunctor.{w, v}.mapCocone
      (SSet.toTop.{v}.mapCocone (coconeOfRepresentable.{v} X))) :=
  isColimitOfPreserves _ (isColimitOfPreserves _ (colimitOfRepresentable.{v} X))

/-- **`|ULift X| ≅ ULift |X|`.** -/
noncomputable def realULiftIso :
    SSet.toTop.{max v w}.obj (SSet.uliftFunctor.{w, v}.obj X) ≅
      TopCat.uliftFunctor.{w, v}.obj (SSet.toTop.{v}.obj X) :=
  IsColimit.coconePointsIsoOfNatIso (isColimit₁ X) (isColimit₂ X) (dIso X)

/-- `|ULift X| ≃ₜ |X|`. -/
noncomputable def realULiftHomeo :
    SSet.toTop.{max v w}.obj (SSet.uliftFunctor.{w, v}.obj X) ≃ₜ SSet.toTop.{v}.obj X :=
  (TopCat.homeoOfIso (realULiftIso X)).trans Homeomorph.ulift

/-- **Weak contractibility is preserved by `ULift`.** -/
theorem wcontr_ulift (h : SignedWordHammockDiagram.ThmA.WContr X) :
    SignedWordHammockDiagram.ThmA.WContr (SSet.uliftFunctor.{w, v}.obj X) := by
  unfold SignedWordHammockDiagram.ThmA.WContr SSetW.IsWeakEquivalence at h ⊢
  let e := realULiftHomeo.{w, v} X
  let k : |(Δ[0] : SSet.{v})| ≃ₜ |(Δ[0] : SSet.{max v w})| := Homeomorph.homeomorphOfUnique _ _
  have heq : (SSet.toTop.map (SignedWordHammockDiagram.ThmA.toPt (SSet.uliftFunctor.{w, v}.obj X))).hom =
      (k : C(_, _)).comp ((SSet.toTop.map (SignedWordHammockDiagram.ThmA.toPt X)).hom.comp (e : C(_, _))) := by
    ext x
    exact Subsingleton.elim _ _
  rw [heq]
  exact (IsWeakHomotopyEquivalence.of_homeomorph k).comp
    (h.comp (IsWeakHomotopyEquivalence.of_homeomorph e))

lemma cocone_ι_comp {X Y : SSet.{v}} (f : X ⟶ Y) (j : X.Elementsᵒᵖ) :
    (coconeOfRepresentable.{v} X).ι.app j ≫ f =
      (coconeOfRepresentable.{v} Y).ι.app (op (Y.elementsMk j.unop.1 (f.app _ j.unop.2))) :=
  uliftYonedaEquiv_symm_comp _ _

/-- **Naturality of `|ULift X| ≅ ULift |X|`.** -/
lemma realULiftIso_naturality {X Y : SSet.{v}} (f : X ⟶ Y) :
    SSet.toTop.{max v w}.map (SSet.uliftFunctor.{w, v}.map f) ≫ (realULiftIso.{w, v} Y).hom =
      (realULiftIso.{w, v} X).hom ≫ TopCat.uliftFunctor.{w, v}.map (SSet.toTop.{v}.map f) := by
  refine (isColimit₁.{w, v} X).hom_ext fun j => ?_
  have h₁ := IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimit₁.{w, v} Y) (isColimit₂.{w, v} Y)
    (dIso.{w, v} Y) (op (Y.elementsMk j.unop.1 (f.app _ j.unop.2)))
  have h₂ := IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimit₁.{w, v} X) (isColimit₂.{w, v} X)
    (dIso.{w, v} X) j
  let j' : Y.Elementsᵒᵖ := op (Y.elementsMk j.unop.1 (f.app _ j.unop.2))
  let ιX : (functorToRepresentables.{v} X).obj j ⟶ X := (coconeOfRepresentable.{v} X).ι.app j
  let ιY : (functorToRepresentables.{v} Y).obj j' ⟶ Y := (coconeOfRepresentable.{v} Y).ι.app j'
  have e : ιX ≫ f = ιY := cocone_ι_comp f j
  have a1 : SSet.toTop.{max v w}.map (SSet.uliftFunctor.{w, v}.map ιX) ≫
      SSet.toTop.map (SSet.uliftFunctor.{w, v}.map f) =
      SSet.toTop.map (SSet.uliftFunctor.{w, v}.map ιY) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun g => SSet.toTop.map (SSet.uliftFunctor.map g)) e
  have a2 : TopCat.uliftFunctor.{w, v}.map (SSet.toTop.{v}.map ιX) ≫
      TopCat.uliftFunctor.{w, v}.map (SSet.toTop.map f) =
      TopCat.uliftFunctor.{w, v}.map (SSet.toTop.map ιY) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun g => TopCat.uliftFunctor.map (SSet.toTop.map g)) e
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (realULiftIso.{w, v} Y).hom) a1).trans ?_
  refine h₁.trans ?_
  refine (congrArg ((dIso.{w, v} Y).hom.app j' ≫ ·) a2.symm).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ TopCat.uliftFunctor.{w, v}.map (SSet.toTop.map f)) h₂.symm)
  exact (Category.assoc _ _ _).symm

/-- **`ULift` preserves weak equivalences of simplicial sets.** -/
theorem isWeakEquivalence_ulift {X Y : SSet.{v}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (SSet.uliftFunctor.{w, v}.map f) := by
  unfold SSetW.IsWeakEquivalence at hf ⊢
  have e : (SSet.toTop.{max v w}.map (SSet.uliftFunctor.{w, v}.map f)).hom =
      ((realULiftHomeo.{w, v} Y).symm : C(_, _)).comp
        ((SSet.toTop.map f).hom.comp (realULiftHomeo.{w, v} X : C(_, _))) := by
    ext x
    apply (realULiftHomeo.{w, v} Y).injective
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, Homeomorph.apply_symm_apply]
    have := congrArg (fun φ => (ConcreteCategory.hom φ) x) (realULiftIso_naturality.{w, v} f)
    simp only [ConcreteCategory.comp_apply] at this
    change ((realULiftIso Y).hom _).down = (SSet.toTop.map f) ((realULiftIso X).hom x).down
    rw [this]
    rfl
  rw [e]
  exact (IsWeakHomotopyEquivalence.of_homeomorph _).comp
    (hf.comp (IsWeakHomotopyEquivalence.of_homeomorph _))

end Real

end StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal
