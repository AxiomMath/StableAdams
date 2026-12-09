module

public import StableAdams.Topology.Category.CGWH.MappingSpace.Composition
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compact-test maps into subspaces and based maps into strict fibres

* `valHom`, `corestrHom`: the inclusion of a subspace as a compact-test map, and the corestriction
  of a compact-test map into a subspace;
* `continuous_hom_subtype_iff`: a family of compact-test maps into a subspace is continuous iff its composite
  with the inclusion is (postcomposition with an inducing map is inducing on compact-open spaces);
* `BMap b i = {f : Yᵢ → E_{i,b} | f(*) = sᵢ(b)}`, the based compact-test maps into the strict fibre.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

section HomSub

variable {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z] {p : Z → Prop}

/-- The inclusion of a subspace as a compact-test map. -/
def valHom (p : Z → Prop) : Hom.{u} {z // p z} Z := ⟨Subtype.val, continuous_subtype_val.continuousGeneratedBy⟩

/-- Corestriction of a compact-test map into a subspace. -/
def corestrHom (f : Hom.{u} A Z) (hf : ∀ a, p (f a)) : Hom.{u} A {z // p z} :=
  ⟨fun a => ⟨f a, hf a⟩, fun _ g => (f.prop g).subtype_mk _⟩

theorem homComp_corestrHom (f : Hom.{u} A Z) (hf : ∀ a, p (f a)) : homComp (corestrHom f hf) (valHom p) = f := rfl

theorem continuous_hom_subtype_iff {W : Type*} [TopologicalSpace W] (φ : W → Hom.{u} A {z // p z}) :
    Continuous φ ↔ Continuous fun w => homComp (φ w) (valHom p) := by
  rw [Topology.ContinuousMapGeneratedBy.continuous_iff, Topology.ContinuousMapGeneratedBy.continuous_iff]
  refine forall_congr' fun i => forall_congr' fun f => ?_
  exact (ContinuousMap.isInducing_postcomp (⟨Subtype.val, continuous_subtype_val⟩ : C({z // p z}, Z))
    IsInducing.subtypeVal).continuous_iff

end HomSub

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

variable (Yf E) in
/-- The based compact-test maps `Yᵢ → E_{i,b}`. -/
abbrev BMap (b : Bse E) (i : Fin n) : Type u :=
  {f : Hom.{u} (Yf.Y i) (Fib E (sing i) b) // f (Yf.y₀ i) = secF E (sing i) b}

end StableAdams.ConnectiveComplexKTheory.Principalization
