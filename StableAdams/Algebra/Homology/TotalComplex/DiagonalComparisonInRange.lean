module

public import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Algebra.Homology.TotalComplex.ComparisonInRange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite-degree diagonal homology comparison

A triangular homology comparison on the rows or columns of a bisimplicial
object gives the corresponding finite-degree comparison on its diagonal.
The maps are the actual alternating face and Eilenberg–Zilber shuffle maps.
-/

open CategoryTheory Limits AlgebraicTopology HomologicalComplex HomologicalComplex₂
open ComplexShape Opposite Simplicial StableAdams.ConnectiveComplexKTheory
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.EilenbergZilber
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject
noncomputable section
universe v u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {C : Type u} [Category.{v} C] [Abelian C]

private def homologyArrowIso
    {K L K' L' : ChainComplex C ℕ} {f : K ⟶ L} {g : K' ⟶ L'}
    (e : Arrow.mk f ≅ Arrow.mk g) (n : ℕ) :
    Arrow.mk (homologyMap f n) ≅ Arrow.mk (homologyMap g n) :=
  Arrow.isoMk ((homologyFunctor C (down ℕ) n).mapIso (asIso e.hom.left))
    ((homologyFunctor C (down ℕ) n).mapIso (asIso e.hom.right)) (by
      change homologyMap e.hom.left n ≫ homologyMap g n =
        homologyMap f n ≫ homologyMap e.hom.right n
      rw [← homologyMap_comp, ← homologyMap_comp]
      exact congrArg (fun φ => homologyMap φ n) e.hom.w)

private theorem homology_epi_of_arrowIso
    {K L K' L' : ChainComplex C ℕ} {f : K ⟶ L} {g : K' ⟶ L'}
    (e : Arrow.mk f ≅ Arrow.mk g) (n : ℕ) (h : Epi (homologyMap g n)) :
    Epi (homologyMap f n) := by
  let _ := h
  let a := homologyArrowIso e n
  have hw : a.hom.left ≫ homologyMap g n = homologyMap f n ≫ a.hom.right := a.hom.w
  rw [← epi_comp_iff_of_isIso (homologyMap f n) a.hom.right, ← hw]
  infer_instance

private theorem homology_isIso_of_arrowIso
    {K L K' L' : ChainComplex C ℕ} {f : K ⟶ L} {g : K' ⟶ L'}
    (e : Arrow.mk f ≅ Arrow.mk g) (n : ℕ) (h : IsIso (homologyMap g n)) :
    IsIso (homologyMap f n) :=
  (Arrow.isIso_iff_isIso_of_isIso (homologyArrowIso e n).hom).mpr h

/-- Row isomorphisms below a diagonal and row epimorphisms through it give a diagonal epimorphism. -/
theorem epi_diagonal_homologyMap_of_rows
    {X Y : BisimplicialObject C} (f : X ⟶ Y) (N : ℕ)
    (hIso : ∀ p q, p + q < N →
      IsIso (homologyMap ((alternatingFaceMapComplex C).map (outerRowMap f q)) p))
    (hEpi : ∀ p q, p + q ≤ N →
      Epi (homologyMap ((alternatingFaceMapComplex C).map (outerRowMap f q)) p)) :
    Epi (homologyMap (F₂.map f) N) := by
  have : Epi (homologyMap (F₁.map f) N) :=
    epi_total_homologyMap_of_rows _ N
      (fun p q h => homology_isIso_of_arrowIso (rowIso_naturality f q) p (hIso p q h))
      (fun p q h => homology_epi_of_arrowIso (rowIso_naturality f q) p (hEpi p q h))
  have heq := congrArg (fun φ => homologyMap φ N) (shuffleMap_naturality f)
  simp only [homologyMap_comp] at heq
  rw [← epi_comp_iff_of_epi (homologyMap (shuffleMap X) N), ← heq]
  infer_instance

/-- A row comparison through the next diagonal gives isomorphisms in the specified lower range. -/
theorem isIso_diagonal_homologyMap_of_rows
    {X Y : BisimplicialObject C} (f : X ⟶ Y) (N : ℕ)
    (hIso : ∀ p q, p + q ≤ N →
      IsIso (homologyMap ((alternatingFaceMapComplex C).map (outerRowMap f q)) p))
    (hEpi : ∀ p q, p + q ≤ N + 1 →
      Epi (homologyMap ((alternatingFaceMapComplex C).map (outerRowMap f q)) p))
    (m : ℕ) (hm : m ≤ N) :
    IsIso (homologyMap (F₂.map f) m) := by
  have : IsIso (homologyMap (F₁.map f) m) :=
    isIso_total_homologyMap_of_rows _ N
      (fun p q h => homology_isIso_of_arrowIso (rowIso_naturality f q) p (hIso p q h))
      (fun p q h => homology_epi_of_arrowIso (rowIso_naturality f q) p (hEpi p q h)) m hm
  have heq := congrArg (fun φ => homologyMap φ m) (shuffleMap_naturality f)
  simp only [homologyMap_comp] at heq
  rw [← isIso_comp_left_iff (homologyMap (shuffleMap X) m), ← heq]
  infer_instance

private def diagonalFlipArrowIso {X Y : BisimplicialObject C} (f : X ⟶ Y) :
    Arrow.mk (F₂.map f) ≅ Arrow.mk (F₂.map ((CategoryTheory.flipFunctor _ _ _).map f)) :=
  (Arrow.isoMk ((alternatingFaceMapComplex C).mapIso (diagFlipIso X))
    ((alternatingFaceMapComplex C).mapIso (diagFlipIso Y)) (by
      simp only [Arrow.mk_hom, Functor.mapIso_hom, F₂, Functor.comp_map]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (diagFlipIso_naturality f).symm)).symm

/-- Column isomorphisms below a diagonal and epimorphisms through it give a diagonal epimorphism. -/
theorem epi_diagonal_homologyMap_of_columns
    {X Y : BisimplicialObject C} (f : X ⟶ Y) (N : ℕ)
    (hIso : ∀ p q, p + q < N →
      IsIso (homologyMap ((alternatingFaceMapComplex C).map (f.app (op ⦋q⦌))) p))
    (hEpi : ∀ p q, p + q ≤ N →
      Epi (homologyMap ((alternatingFaceMapComplex C).map (f.app (op ⦋q⦌))) p)) :
    Epi (homologyMap (F₂.map f) N) :=
  homology_epi_of_arrowIso (diagonalFlipArrowIso f) N
    (epi_diagonal_homologyMap_of_rows ((CategoryTheory.flipFunctor _ _ _).map f) N hIso hEpi)

/-- Finite-degree column comparisons induce finite-degree diagonal homology isomorphisms. -/
theorem isIso_diagonal_homologyMap_of_columns
    {X Y : BisimplicialObject C} (f : X ⟶ Y) (N : ℕ)
    (hIso : ∀ p q, p + q ≤ N →
      IsIso (homologyMap ((alternatingFaceMapComplex C).map (f.app (op ⦋q⦌))) p))
    (hEpi : ∀ p q, p + q ≤ N + 1 →
      Epi (homologyMap ((alternatingFaceMapComplex C).map (f.app (op ⦋q⦌))) p))
    (m : ℕ) (hm : m ≤ N) :
    IsIso (homologyMap (F₂.map f) m) :=
  homology_isIso_of_arrowIso (diagonalFlipArrowIso f) m
    (isIso_diagonal_homologyMap_of_rows ((CategoryTheory.flipFunctor _ _ _).map f) N hIso hEpi m hm)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
