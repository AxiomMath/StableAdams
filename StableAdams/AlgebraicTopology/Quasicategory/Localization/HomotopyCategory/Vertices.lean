module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.AlgebraFamilyHomotopy
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Triangle

@[expose] public section

/-!
# Vertices of the localization

* `thick0_sub`, `thick0_endo`, **`snerve_vtx_ext`** (generic): a vertex of the simplicial nerve of a simplicial
  category is determined by its object (the endomorphism simplicial set of the one-point thickening is a point, so
  the enriched functor is forced by `map_id`);
* **`ell_vtx_surj`** (generic): every vertex of `L(C, W) = N_hc Q H(C, W)` is the localized vertex `ℓ A` of an object
  `A` of `C`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SimplicialCategory

universe w v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

lemma thick0_sub (o : SimplicialThickening (ULift.{w} (Fin 1))) (U : SimplexCategoryᵒᵖ) :
    Subsingleton ((o ⟶[SSet.{w}] o).obj U) := by
  constructor
  intro a b
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => ?_)
  swap
  · exact InducedCategory.hom_ext (Subsingleton.elim _ _)
  apply SimplicialThickening.Path.ext
  ext t
  have ht : t = o.as := Subsingleton.elim _ _
  subst ht
  exact ⟨fun _ => (b.obj i).left, fun _ => (a.obj i).left⟩

lemma thick0_endo (o : SimplicialThickening (ULift.{w} (Fin 1))) :
    toUnit _ ≫ eId SSet.{w} o = 𝟙 (o ⟶[SSet.{w}] o) := by
  apply NatTrans.ext
  funext U
  have := thick0_sub o U
  exact ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _

/-- **A vertex of a simplicial nerve is determined by its object.** -/
lemma snerve_vtx_ext {O : Type u} [Category.{v} O] [SimplicialCategory O]
    (F G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) O)
    (h : F.obj ⟨⟨0⟩⟩ = G.obj ⟨⟨0⟩⟩) : F = G := by
  have key : ∀ (H : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) O)
      (o : SimplicialThickening (ULift.{v} (Fin 1))), H.map o o = toUnit _ ≫ eId SSet.{v} (H.obj o) := by
    intro H o
    calc H.map o o = (toUnit _ ≫ eId SSet.{v} o) ≫ H.map o o := by rw [thick0_endo, Category.id_comp]
      _ = toUnit _ ≫ eId SSet.{v} (H.obj o) := by rw [Category.assoc, H.map_id]
  have hobj : ∀ X, F.obj X = G.obj X := fun X => by
    obtain ⟨⟨i⟩⟩ := X
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h
  have hgen : ∀ (a b : O) (e : a = b), eId SSet.{v} a ≫ eqToHom (by rw [e]) = eId SSet.{v} b := by
    rintro a _ rfl
    simp
  refine EnrichedFunctor.ext SSet.{v} hobj fun X Y => ?_
  obtain ⟨⟨i⟩⟩ := X
  obtain ⟨⟨j⟩⟩ := Y
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [key F, key G, Category.assoc, hgen _ _ (hobj _)]

/-- **Every vertex of the localization is a localized object.** -/
theorem ell_vtx_surj {C : Type (max u v)} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]
    (y : (LL.{v, u} W) _⦋0⦌) : ∃ A : C, (ell W).app (op ⦋0⦌) (ComposableArrows.mk₀ A) = y :=
  ⟨y.obj ⟨⟨0⟩⟩, snerve_vtx_ext _ _ rfl⟩

open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
