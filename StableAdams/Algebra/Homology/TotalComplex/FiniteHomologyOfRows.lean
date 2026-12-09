module

public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic

@[expose] public section

noncomputable section
open CategoryTheory Limits HomologicalComplex
open StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
universe u v
namespace StableAdams.AnalyticFiniteHomology

abbrev row {R : Type u} [Ring R]
    (K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (q : ℕ) : ChainComplex (ModuleCat.{v} R) ℕ :=
  ((eval (ModuleCat.{v} R) (ComplexShape.down ℕ) q).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj K

theorem fg_total_of_rows {R : Type u} [Ring R] (n : ℕ)
    (K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (h : ∀ q m, AddGroup.FG ((row K q).homology m)) :
    AddGroup.FG ((K.total (ComplexShape.down ℕ)).homology n) := by
  induction n generalizing K with
  | zero =>
    apply fg_homology_X₂ (HomologicalComplex₂.rowZeroShortComplex_shortExact K) 0 (h 0 0)
    have hz := (extend_exactAt (K.rowsSucc.total (ComplexShape.down ℕ))
      (ComplexShape.embeddingDownNatAdd 1) 0 (fun _ => by simp)).isZero_homology
    have : Subsingleton (((K.rowsSucc.total (ComplexShape.down ℕ)).extend
        (ComplexShape.embeddingDownNatAdd 1)).homology 0) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    exact fg_of_subsingleton
  | succ n ih =>
    apply fg_homology_X₂ (HomologicalComplex₂.rowZeroShortComplex_shortExact K) (n+1) (h 0 (n+1))
    have hf := ih K.rowsSucc (fun q m => h (q+1) m)
    exact fg_of_addEquiv
      ((K.rowsSucc.total (ComplexShape.down ℕ)).extendHomologyIso
        (ComplexShape.embeddingDownNatAdd 1) (ComplexShape.embeddingDownNatAdd_f 1 n)).symm.toLinearEquiv.toAddEquiv hf

theorem finite_total_of_rows {k : Type u} [Field k] [Finite k] (n : ℕ)
    (K : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (h : ∀ q m, FiniteDimensional k ((row K q).homology m)) :
    FiniteDimensional k ((K.total (ComplexShape.down ℕ)).homology n) := by
  have hf : AddGroup.FG ((K.total (ComplexShape.down ℕ)).homology n) := by
    apply fg_total_of_rows n K
    intro q m
    have := h q m
    have : Finite ((row K q).homology m) := Module.finite_of_finite k
    infer_instance
  have : Module.Finite ℤ ((K.total (ComplexShape.down ℕ)).homology n) :=
    Module.Finite.iff_addGroup_fg.mpr hf
  exact Module.Finite.of_restrictScalars_finite ℤ k _

theorem finite_total_of_columns {k : Type u} [Field k] [Finite k] (n : ℕ)
    (K : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (h : ∀ p q, FiniteDimensional k ((K.X p).homology q)) :
    FiniteDimensional k ((K.total (ComplexShape.down ℕ)).homology n) := by
  have := finite_total_of_rows n K.flip (fun q m => h q m)
  exact Module.Finite.equiv
    (homologyMapIso (K.totalFlipIso (ComplexShape.down ℕ)) n).toLinearEquiv

end StableAdams.AnalyticFiniteHomology
