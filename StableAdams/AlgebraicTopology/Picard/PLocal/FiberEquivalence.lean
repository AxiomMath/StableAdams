module

public import StableAdams.AlgebraicTopology.Picard.PLocal.FiberVertex
public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.TriangleOfHomEdge
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.Conservative
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.EdgeClass
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.VertexClassFunctor
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.ModuleUnitActionTriangle
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Isomorphisms of the ordinary localization are equivalences of the actual fibre

* **`eqRel_lv_of_iso`** (generic): for a relative category `(A, W)`, an isomorphism
  `W.Q a ≅ W.Q b` of the ordinary localization gives an equivalence edge `ℓa → ℓb` of `L(A, W) = N_hc Q H(A, W)`
  (the vertex of `Q H(a, b)` representing the class of the isomorphism under ReducedFreeAlgebraMonad `fromLoc` and `chi`, its
  coherent edge `edgePt`, and the conservativity `ll_isEquivEdge_of_marked`);
* **`vtx_eqRel_iff`**: for the actual `p`-local fibre, `vtx A ∼ vtx B` iff `A ≅ B` in `(W_{J_p})⁻¹ (SObj CofSp 1)`;
* **`core_components_iso`**: components of the invertible core `K_p` are isomorphism classes of their representing
  labelled families in the ordinary localization (with `vtx_surjective`, every vertex is represented).
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet QCat

universe w v

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

section Generic

variable {A : Type (max w v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- The class in the component category of `L(A, W)` of an isomorphism of `W⁻¹A`. -/
def pwIso {a b : A} (i : W.Q.obj a ≅ W.Q.obj b) : (show PW W from a) ≅ (show PW W from b) :=
  (chi W).mapIso ((fromLoc W).mapIso i)

theorem ulE0_lv (a : A) : ulE0 W (lv W a) = StableAdams.SectionedFibrationClassification.CohEq.vtx (show StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU.ULiftEnr
    (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W)) from a) :=
  StableAdams.SectionedFibrationClassification.CohEq.vtx_ext rfl

lemma ulE_δ0 (F : (LL W) _⦋1⦌) : (hnW W).δ 0 (ulE W F) = ulE0 W ((LL W).δ 0 F) :=
  (NatTrans.naturality_apply (CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).hom
    (SimplexCategory.δ (0 : Fin 2)).op F).symm

/-- **Isomorphisms of `W⁻¹A` are equivalences of localized vertices.** -/
theorem eqRel_lv_of_iso {a b : A} (i : W.Q.obj a ≅ W.Q.obj b) : CTest.EqRel (LL W) (lv W a) (lv W b) := by
  obtain ⟨f, hf⟩ := SSet.π₀.mk_surjective (pwIso W i).hom
  let G := StableAdams.SectionedFibrationClassification.CohEq.edgePt (StableAdams.SectionedFibrationClassification.CohEq.ptOf f)
  let F : (LL W) _⦋1⦌ := (CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).inv.app _ G
  have hG : ulE W F = G := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).inv_hom_id (op ⦋1⦌)) G
    exact e
  have hmark : StableAdams.SectionedFibrationClassification.CohEq.IsMarked (ulE W F) := by
    rw [hG]
    change IsIso (StableAdams.SectionedFibrationClassification.CompCat.vArr (StableAdams.SectionedFibrationClassification.CohEq.vArrow G))
    erw [StableAdams.SectionedFibrationClassification.CohEq.vArrow_edgePt, StableAdams.SectionedFibrationClassification.CohEq.ptOf_app]
    have key : IsIso (pwIso W i).hom := inferInstance
    rw [← hf] at key
    exact key
  have he := ll_isEquivEdge_of_marked W F hmark
  have inj : ∀ x y : (LL W) _⦋0⦌, ulE0 W x = ulE0 W y → x = y := fun x y h =>
    ((CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).app (op ⦋0⦌)).toEquiv.injective h
  have h1 : (LL W).δ 1 F = lv W a := by
    apply inj
    rw [← ulE_δ1, hG]
    exact (StableAdams.SectionedFibrationClassification.CohEq.edgePt_δ₁ _).trans (ulE0_lv W a).symm
  have h0 : (LL W).δ 0 F = lv W b := by
    apply inj
    rw [← ulE_δ0, hG]
    exact (StableAdams.SectionedFibrationClassification.CohEq.edgePt_δ₀ _).trans (ulE0_lv W b).symm
  exact ⟨_, isEquivEdge_ofEq _ h1 h0 he⟩

end Generic

variable (p : ℕ)

/-- **Isomorphisms of `(W_{J_p})⁻¹ (SObj CofSp 1)` are equivalences of the actual fibre.** -/
theorem vtx_eqRel_of_iso (A B : SObj StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric.CofSp 1) :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    Nonempty ((W1 p).Q.obj A ≅ (W1 p).Q.obj B) → CTest.EqRel (fibre p) (vtx p A) (vtx p B) := by
  rintro ⟨i⟩
  letI := (pres_monoidal p).1.1
  letI : (fibre p).Quasicategory := by
    rw [fibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
  exact CTest.eqRel_map (fibreIso p).inv (eqRel_lv_of_iso (W1 p) i)

/-- **Components dictionary**: `vtx A ∼ vtx B` in the actual fibre iff `A ≅ B` in `(W_{J_p})⁻¹ (SObj CofSp 1)`. -/
theorem vtx_eqRel_iff (A B : SObj StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric.CofSp 1) :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    CTest.EqRel (fibre p) (vtx p A) (vtx p B) ↔ Nonempty ((W1 p).Q.obj A ≅ (W1 p).Q.obj B) :=
  ⟨eqRel_vtx_iso p A B, vtx_eqRel_of_iso p A B⟩

/-- **Components of `K_p` are isomorphism classes in the ordinary `p`-local localization**: two invertible objects
represented by labelled families `A`, `B` lie in the same component of the invertible core iff `A ≅ B` in
`(W_{J_p})⁻¹ (SObj CofSp 1)`. -/
theorem core_components_iso (x y : (full p : SSet.{1}) _⦋0⦌) (A B : SObj StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric.CofSp 1)
    (hA : x.val = vtx p A) (hB : y.val = vtx p B) :
    letI := (pres_monoidal p).1.1
    letI : (fibre p).Quasicategory := by
      rw [fibre, KanFib.fib_eq]
      exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
    π₀.mk (Core.cv x) = π₀.mk (Core.cv y) ↔ Nonempty ((W1 p).Q.obj A ≅ (W1 p).Q.obj B) := by
  letI := (pres_monoidal p).1.1
  letI : (fibre p).Quasicategory := by
    rw [fibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (pres p) (CoCart.vtx 1)
  refine (core_components p x y).trans ?_
  rw [hA, hB]
  exact vtx_eqRel_iff p A B

end StableAdams.AlgebraicPermutativeCategories.PicardCore
