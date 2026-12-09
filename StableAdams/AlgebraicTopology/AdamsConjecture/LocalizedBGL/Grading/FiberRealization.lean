module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Components
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realizations of grading fibres

The actual grading decomposes each simplicial level into a disjoint union of its
fibres. The realized inclusion of any fibre is bijective on positive homotopy
groups, without a Kan or specialness hypothesis.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.SimplicialModel
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

private theorem gradingFiberDesc_congr (G : GradedGamma.{u}) (n : ℕ) {W : SSet.{u}}
    (f : ∀ I : ULift.{u} (Vec n), G.fiber n I.down ⟶ W) {I J : Vec n}
    (h : I = J) (K : SimplexCategoryᵒᵖ) (x : (G.E.level n).obj K)
    (hx : G.grade n K x = I) (hy : G.grade n K x = J) :
    (f ⟨I⟩).app K ⟨x, hx⟩ = (f ⟨J⟩).app K ⟨x, hy⟩ := by
  subst J
  rfl

/-- Maps out of a graded level, specified separately on its actual fibres. -/
def gradingFiberDesc (G : GradedGamma.{u}) (n : ℕ) {W : SSet.{u}}
    (f : ∀ I : ULift.{u} (Vec n), G.fiber n I.down ⟶ W) : G.E.level n ⟶ W where
  app K := TypeCat.ofHom fun x => (f ⟨G.grade n K x⟩).app K ⟨x, rfl⟩
  naturality K L θ := by
    ext x
    exact (gradingFiberDesc_congr G n f (G.grade_map n θ x) L _ rfl
      (G.grade_map n θ x)).trans
        (NatTrans.naturality_apply (f ⟨G.grade n K x⟩) θ ⟨x, rfl⟩)

/-- Restricting a fibrewise-defined map recovers its specified component. -/
theorem gradingFiberIncl_desc (G : GradedGamma.{u}) (n : ℕ) {W : SSet.{u}}
    (f : ∀ I : ULift.{u} (Vec n), G.fiber n I.down ⟶ W) (I : ULift.{u} (Vec n)) :
    gradingFiberIncl G n I.down ≫ gradingFiberDesc G n f = f I := by
  ext K x
  rcases I with ⟨I⟩
  rcases x with ⟨x, hx⟩
  exact gradingFiberDesc_congr G n f hx K x rfl hx

/-- The actual fibre inclusions exhibit a graded level as their coproduct. -/
def gradingFiberIsColimit (G : GradedGamma.{u}) (n : ℕ) :
    IsColimit (Cofan.mk (G.E.level n)
      (fun I : ULift.{u} (Vec n) => gradingFiberIncl G n I.down)) :=
  Cofan.IsColimit.mk _ (fun s => gradingFiberDesc G n s.inj)
    (fun s I => gradingFiberIncl_desc G n s.inj I) (fun s m hm => by
      ext K x
      have h := congrArg (fun t => t.app K ⟨x, rfl⟩) (hm ⟨G.grade n K x⟩)
      exact h)

/-- The canonical isomorphism from the coproduct of actual grading fibres. -/
def gradingFiberSigmaIso (G : GradedGamma.{u}) (n : ℕ) :
    (∐ fun I : ULift.{u} (Vec n) => G.fiber n I.down) ≅ G.E.level n :=
  (colimit.isColimit _).coconePointUniqueUpToIso (gradingFiberIsColimit G n)

/-- The canonical coproduct isomorphism sends each summand to its actual inclusion. -/
theorem gradingFiberSigmaIso_incl (G : GradedGamma.{u}) (n : ℕ)
    (I : ULift.{u} (Vec n)) :
    Sigma.ι (fun J : ULift.{u} (Vec n) => G.fiber n J.down) I ≫
      (gradingFiberSigmaIso G n).hom = gradingFiberIncl G n I.down :=
  colimit.comp_coconePointUniqueUpToIso_hom (gradingFiberIsColimit G n) ⟨I⟩

/-- The homeomorphic realized disjoint-union comparison for an actual graded level. -/
def gradingRealizationMap (G : GradedGamma.{u}) (n : ℕ) :
    TopCat.of (Σ I : ULift.{u} (Vec n), SSet.toTop.obj (G.fiber n I.down)) ⟶
      SSet.toTop.obj (G.E.level n) :=
  realizationSigmaHom (fun I : ULift.{u} (Vec n) => G.fiber n I.down) ≫
    SSet.toTop.map (gradingFiberSigmaIso G n).hom

instance (G : GradedGamma.{u}) (n : ℕ) : IsIso (gradingRealizationMap G n) := by
  unfold gradingRealizationMap
  infer_instance

/-- The realization comparison evaluates to the literal realized fibre inclusion. -/
theorem gradingRealizationMap_apply (G : GradedGamma.{u}) (n : ℕ)
    (I : ULift.{u} (Vec n)) (x : SSet.toTop.obj (G.fiber n I.down)) :
    gradingRealizationMap G n ⟨I, x⟩ = SSet.toTop.map (gradingFiberIncl G n I.down) x := by
  rw [gradingRealizationMap, ConcreteCategory.comp_apply, realizationSigmaHom_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, gradingFiberSigmaIso_incl]

/-- Realized grading-fibre inclusions are bijective on every positive homotopy group. -/
theorem gradingFiberIncl_homotopyGroup_bijective (G : GradedGamma.{u}) (n : ℕ)
    (I : Vec n) (x : SSet.toTop.obj (G.fiber n I)) (k : ℕ) :
    Function.Bijective (homotopyGroupMap (Fin (k + 1))
      (SSet.toTop.map (gradingFiberIncl G n I)).hom x) := by
  have he : (SSet.toTop.map (gradingFiberIncl G n I)).hom =
      (gradingRealizationMap G n).hom.comp
        (ContinuousMap.sigmaMk (X := fun J : ULift.{u} (Vec n) =>
          SSet.toTop.obj (G.fiber n J.down)) (ULift.up I)) := by
    ext y
    exact (gradingRealizationMap_apply G n (ULift.up I) y).symm
  rw [he, homotopyGroupMap_comp]
  exact ((isWeakHomotopyEquivalence_of_isIso (gradingRealizationMap G n)).2 k _).comp
    (bijective_homotopyGroupMap_sigmaMk (T := fun J : ULift.{u} (Vec n) =>
      SSet.toTop.obj (G.fiber n J.down)) (Fin (k + 1)) (ULift.up I) x)

/-- Fibrewise trivial fundamental groups give trivial fundamental groups at every realized point. -/
theorem gradingLevel_piOne_subsingleton (G : GradedGamma.{u}) (n : ℕ)
    (h : ∀ I : Vec n, ∀ x : SSet.toTop.obj (G.fiber n I),
      Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj (G.fiber n I)) x))
    (y : SSet.toTop.obj (G.E.level n)) :
    Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj (G.E.level n)) y) := by
  obtain ⟨⟨I, x⟩, hx⟩ :=
    (TopCat.homeoOfIso (asIso (gradingRealizationMap G n))).surjective y
  change gradingRealizationMap G n ⟨I, x⟩ = y at hx
  rw [gradingRealizationMap_apply] at hx
  subst y
  let _ := h I.down x
  exact (gradingFiberIncl_homotopyGroup_bijective G n I.down x 0).surjective.subsingleton

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
