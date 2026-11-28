module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Precomposition and the reflection unit in a simplicial model category

For any simplicial model data `D` (`StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.SimplicialModelData`, with its own SM7 field):

* `smdAdj D A : A ⊗ - ⊣ Map(A, -)`, from the tensor adjunction of `D`;
* `precomp_trivFib`: for a trivial cofibration `i : A ⟶ B` (arbitrary `A`) and a fibrant `Z`, the actual
  precomposition map `Map(B, Z) ⟶ Map(A, Z)` is a trivial Kan fibration (SM7 at the terminal-target corner);
* `reflUnit D E : E ⟶ refl D E`: the unit of the functorial `(trivial cofibration, fibration)` factorization of
  `E ⟶ *`, a trivial cofibration (`reflUnit_trivCof`) with fibrant target (`refl_fibrant`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M] (D : SimplicialModelData M)

include D

/-- **The tensor adjunction** `A ⊗ - ⊣ Map(A, -)` of simplicial model data. -/
def smdAdj (A : M) : D.tensor.obj A ⊣ (sHomFunctor M).obj (op A) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K B => D.tensorEquiv A B K
      homEquiv_naturality_left_symm := fun {K K' B} k g => by
        apply (D.tensorEquiv A B K).injective
        erw [Equiv.apply_symm_apply, D.tensorEquiv_naturality_K, Equiv.apply_symm_apply]
        rfl
      homEquiv_naturality_right := fun {K B B'} g b => D.tensorEquiv_naturality_B A K b g }

/-- **Precomposition by a trivial cofibration into a fibrant object is a trivial Kan fibration** (any source). -/
theorem precomp_trivFib {A B : M} (i : A ⟶ B) [Cofibration i] [WeakEquivalence i] (Z : M) [IsFibrant Z] :
    IsKanFibration (((sHomFunctor M).map i.op).app Z) ∧
      SSetW.IsWeakEquivalence (((sHomFunctor M).map i.op).app Z) := by
  haveI := (smdAdj D A).rightAdjoint_preservesLimits
  haveI := (smdAdj D B).rightAdjoint_preservesLimits
  haveI : Fibration (terminal.from Z) := (isFibrant_iff Z).1 ‹_›
  let sq := Functor.PullbackObjObj.ofIsTerminal (sHomFunctor M) i (terminal.from Z) terminalIsTerminal
  have h := D.sm7 i (terminal.from Z) sq
  exact ⟨h.1, h.2 (Or.inl inferInstance)⟩

/-! ### The small-object reflection unit -/

/-- The functorial `(trivial cofibration, fibration)` factorization of `E ⟶ *`. -/
abbrev reflData' (E : M) := D.factTrivCof.factorizationData (terminal.from E)

/-- The reflection `L E`. -/
abbrev refl (E : M) : M := (reflData' D E).Z

/-- **The reflection unit** `E ⟶ L E`. -/
abbrev reflUnit (E : M) : E ⟶ refl D E := (reflData' D E).i

theorem reflUnit_trivCof (E : M) : trivialCofibrations M (reflUnit D E) := (reflData' D E).hi

theorem refl_fibrant (E : M) : IsFibrant (refl D E) := by
  rw [isFibrant_iff]
  have h := (reflData' D E).hp
  have e : terminal.from (refl D E) = (reflData' D E).p := Subsingleton.elim _ _
  rw [e]; exact (fibration_iff _).2 h

end StableAdams.SmashingLocalization
