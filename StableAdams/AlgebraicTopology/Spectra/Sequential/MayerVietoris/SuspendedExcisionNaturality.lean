module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.IteratedSuspension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realizations of commutative squares of pointed simplicial sets

`realHom_comm`: a commutative square `a ≫ b = c ≫ d` of pointed simplicial sets gives the
pointwise identity `|b| (|a| x) = |d| (|c| x)` of the realized maps.
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp

/-! ### The realized squares -/

section Real

variable {A B C D : PtSSet.{u}} {g : A ⟶ C} {i : A ⟶ B} {i' : C ⟶ D} {g' : B ⟶ D}

theorem realHom_comm {X Y Z W : PtSSet.{u}} {a : X ⟶ Y} {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W}
    (h : a ≫ b = c ≫ d) (x : (realPtCW X).X) :
    (ReducedSuspensionCWStructure.Susp.realHom b).f ((ReducedSuspensionCWStructure.Susp.realHom a).f x) = (ReducedSuspensionCWStructure.Susp.realHom d).f ((ReducedSuspensionCWStructure.Susp.realHom c).f x) := by
  have := congrArg (fun φ => (SSet.toTop.map (PtSSet.toSSet.map φ)).hom x) h
  simp only [Functor.map_comp, TopCat.hom_comp] at this
  exact this

variable {A' B' C' D' : PtSSet.{u}} {g₂ : A' ⟶ C'} {i₂ : A' ⟶ B'} {i'₂ : C' ⟶ D'} {g'₂ : B' ⟶ D'}

end Real

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
