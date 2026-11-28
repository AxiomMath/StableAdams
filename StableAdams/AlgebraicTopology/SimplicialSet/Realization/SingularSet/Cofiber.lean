module

public import StableAdams.AlgebraicTopology.SimplicialSet.Retractive.SingularCollapse
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial cofiber of a singular inclusion and the singular complex of the quotient

For `T : TopCat.{0}`, `A : Set T`, `p ∈ A`, write `C = Sing T ⊔_{Sing A} Δ[0]` for the actual simplicial
strict collapse `(strictPushout (singularInclusion T A p hp)).E`, and `T/A = pushP (collapseAttach T A)` for the
ordinary topological quotient.

* **`cofSing`**: the actual simplicial map `C ⟶ Sing(T/A)`, adjoint to the realized comparison
  `nativeStrictCounit`;
* **`cofSing_counit`**: `|cofSing| ≫ ε = nativeStrictCounit`;
* **`cofSing_weak`**: under `IsClosedHEP A`, `cofSing` is a weak equivalence of simplicial sets (from
  `nativeStrictCounit_weak` and the weak counit, by right cancellation);
* **`cofSing_left`**, **`cofSing_base`**: the quotient and base legs — `strictLeft ≫ cofSing = Sing(T → T/A)` and
  `strictBase ≫ cofSing` is the singular point at the collapsed point;
* **`cofSing_section`**: compatibility with the retained basepoints.

No preservation of pushouts by `Sing` is assumed: `cofSing` is the actual adjoint map.
-/

open CategoryTheory Limits Simplicial Topology Set
open StableAdams.ArithmeticFractureSquare.RetBar StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

variable (T : TopCat.{0}) (A : Set T) (p : T) (hp : p ∈ A)

/-- The ordinary topological quotient `T/A`. -/
abbrev quot : TopCat.{0} := TopCat.of (pushP (collapseAttach T A))

/-- The actual quotient map `T ⟶ T/A`. -/
def quotMap : T ⟶ quot T A := TopCat.ofHom (Pushout.inB (collapseAttach T A))

/-- The collapsed point of `T/A`. -/
def quotPt : quot T A := Pushout.inX (collapseAttach T A) PUnit.unit

theorem quotMap_mem (a : T) (ha : a ∈ A) : quotMap T A a = quotPt T A :=
  Pushout.inB_eq_inX (f := collapseAttach T A) ⟨a, ha⟩

/-- The actual simplicial cofiber `Sing T ⊔_{Sing A} Δ[0]`. -/
abbrev cofE : SSet.{0} := (strictPushout (singularInclusion T A p hp)).E

/-- **The actual comparison** `Sing T ⊔_{Sing A} Δ[0] ⟶ Sing(T/A)`. -/
def cofSing : cofE T A p hp ⟶ TopCat.toSSet.obj (quot T A) :=
  sSetTopAdj.homEquiv _ _ (TopCat.ofHom (nativeStrictCounit T A p hp))

theorem cofSing_counit :
    SSet.toTop.map (cofSing T A p hp) ≫ sSetTopAdj.counit.app (quot T A) =
      TopCat.ofHom (nativeStrictCounit T A p hp) := by
  unfold cofSing
  erw [← sSetTopAdj.homEquiv_counit, Equiv.symm_apply_apply]

/-- **The comparison is a weak equivalence** under the closed HEP. -/
theorem cofSing_weak (hA : IsClosedHEP.{0} A) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cofSing T A p hp) := by
  unfold StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
  refine StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit (quot T A)) ?_
  have h := congrArg TopCat.Hom.hom (cofSing_counit T A p hp)
  rw [TopCat.hom_comp] at h
  rw [h]
  exact nativeStrictCounit_weak T A p hp hA

/-- **The quotient leg**: `strictLeft ≫ cofSing = Sing(T ⟶ T/A)`. -/
theorem cofSing_left :
    (strictLeft (singularInclusion T A p hp)).f ≫ cofSing T A p hp = TopCat.toSSet.map (quotMap T A) := by
  apply (sSetTopAdj.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit]
  erw [Adjunction.homEquiv_counit]
  rw [Functor.map_comp, Category.assoc, cofSing_counit]
  erw [sSetTopAdj.counit.naturality]
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact nativeStrictCounit_left T A p hp x

/-- **The base leg**: `strictBase ≫ cofSing` is the singular point at the collapsed point. -/
theorem cofSing_base :
    (strictBase (singularInclusion T A p hp)).f ≫ cofSing T A p hp =
      sSetTopAdj.homEquiv _ _ (TopCat.ofHom (ContinuousMap.const _ (quotPt T A))) := by
  apply (sSetTopAdj.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  simp only [Adjunction.homEquiv_counit]
  rw [Functor.map_comp, Category.assoc, cofSing_counit]
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact nativeStrictCounit_base T A p hp x

/-- **The basepoint triangle**: the section of the cofiber goes to the singular point at `T/A`'s collapsed point. -/
theorem cofSing_section :
    (strictPushout (singularInclusion T A p hp)).s ≫ cofSing T A p hp =
      (pointSing (quot T A) (quotPt T A)).s :=
  cofSing_base T A p hp

end StableAdams.ConnectiveComplexKTheory.CWTransport
