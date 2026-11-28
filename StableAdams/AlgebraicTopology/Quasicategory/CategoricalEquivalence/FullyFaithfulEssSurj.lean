module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorization
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightInnerFibration
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.FullyFaithfulBoundaryLift
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorizationProperties
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TrivialPathFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fully faithful and essentially surjective maps of quasicategories are `J`-equivalences

For a map `f : X → Y` of quasicategories which is a Kan–Quillen weak equivalence on every actual
right mapping space `Map^R` and whose `h₂ f` is essentially surjective:

* the literal equivalence-arrow path factorization `f = i ≫ p` (`PfProps.pi`, `PfProps.pp`) has `p`
  an inner fibration, weak on right mapping spaces and surjective on vertices
  (`equivalence_arrow_path_factorization_properties`);
* by the positive-boundary reduction (`StableAdams.SectionedFibrationClassification.fully_faithful_inner_fibration_positive_boundary_reduction`,
  whose higher-dimensional case is the proved `endpoint_boundary_extension_weak`), `p` is an actual
  trivial Kan fibration;
* `trivial_path_factorization_j_inverse` gives `g` with actual `J`-homotopies `g f ≃ 1`, `f g ≃ 1`;
* `JInv.jInverse_precomp`: for every quasicategory `D`, `f^* : D^Y → D^X` has inverse `g^*` up to
  actual `J`-homotopies of the full functor `∞`-categories, compatibly with postcomposition.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PfProps StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.JInv SSet

/-- **Fully faithful + essentially surjective ⇒ `J`-inverse** (quasicategory form). The forward map
is the original `f`, and the trivial fibration is the literal `pp f` of the path factorization. -/
theorem qcat_ff_es_jInverse {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (hW : ∀ a b : X _⦋0⦌, SSetW.IsWeakEquivalence (OrdJoin.mapR f a b))
    (hes : ∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌,
      Nonempty ((Truncated.HomotopyCategory₂.mk (f.app _ x) : h2 Y) ≅ Truncated.HomotopyCategory₂.mk y)) :
    ((MorphismProperty.monomorphisms SSet.{u}).rlp (pp f) ∧ SSet.modelCategoryQuillen.J.rlp (pp f) ∧
        SSetW.IsWeakEquivalence (pp f)) ∧
    ∃ g : Y ⟶ X, Nonempty (JHomotopy (g ≫ f) (𝟙 Y)) ∧ Nonempty (JHomotopy (f ≫ g) (𝟙 X)) ∧
      pi f ≫ pp f = f := by
  obtain ⟨-, hinner, hPq, -, hmapR, hsurj, -⟩ := equivalence_arrow_path_factorization_properties f
  haveI := hinner
  have h := (StableAdams.SectionedFibrationClassification.fully_faithful_inner_fibration_positive_boundary_reduction (pp f) (hmapR hW)).2 (hsurj hes)
  exact ⟨h, trivial_path_factorization_j_inverse f ⟨h.2.1, h.2.2⟩⟩

/-- **Fully faithful + essentially surjective maps of quasicategories are categorical equivalences**,
with the full functor-category consequence: there is `g : Y → X` with actual `J`-homotopies
`g f ≃ 1_Y`, `f g ≃ 1_X`; for every quasicategory `D` the original precomposition
`f^* : D^Y → D^X` has inverse `g^*` up to actual `J`-homotopies of the full functor
`∞`-categories, and the transported witnesses commute with postcomposition; `f` is a categorical
equivalence (`JInv.IsCatEquivJ f`) and satisfies all four functor-core tests. -/
theorem qcat_ff_es_categorical_equivalence {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (hW : ∀ a b : X _⦋0⦌, SSetW.IsWeakEquivalence (OrdJoin.mapR f a b))
    (hes : ∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌,
      Nonempty ((Truncated.HomotopyCategory₂.mk (f.app _ x) : h2 Y) ≅ Truncated.HomotopyCategory₂.mk y)) :
    (∃ (g : Y ⟶ X) (A : JHomotopy (g ≫ f) (𝟙 Y)) (B : JHomotopy (f ≫ g) (𝟙 X)),
      ∀ (D : SSet.{u}) [D.Quasicategory],
        (Fun Y D).Quasicategory ∧ (Fun X D).Quasicategory ∧
        Nonempty (JHomotopy (pre D f ≫ pre D g) (𝟙 (Fun Y D))) ∧
        Nonempty (JHomotopy (pre D g ≫ pre D f) (𝟙 (Fun X D))) ∧
        ∀ {D' : SSet.{u}} (φ : D ⟶ D'), (post φ Y ▷ J.{u}) ≫ tr D' A.H = tr D A.H ≫ post φ Y ∧
          (post φ X ▷ J.{u}) ≫ tr D' B.H = tr D B.H ≫ post φ X) ∧
    IsCatEquivJ f ∧ CET.T1 f ∧ CET.T2 f ∧ CET.T3 f ∧ CET.T4 f := by
  obtain ⟨-, g, ⟨A⟩, ⟨B⟩, -⟩ := qcat_ff_es_jInverse f hW hes
  have hT2 : CET.T2 f := ⟨g, ⟨B⟩, ⟨A⟩⟩
  obtain ⟨h12, h23, h34, h2c⟩ := categorical_equivalence_functor_core_test f
  exact ⟨⟨g, A, B, fun D _ => jInverse_precomp D f g A B⟩, h2c hT2, h12.2 hT2, hT2, h23.1 hT2,
    h34.1 (h23.1 hT2)⟩

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition
