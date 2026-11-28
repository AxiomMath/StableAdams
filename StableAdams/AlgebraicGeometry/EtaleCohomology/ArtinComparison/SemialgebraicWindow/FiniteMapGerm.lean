module

public import Mathlib.RingTheory.FiniteType
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Neighbourhoods of fibres of closed maps

* `restrict_zero_mono`: vanishing on `S'` gives vanishing on `S ⊆ S'` (actual inclusion equation);
* `exists_open_preimage_subset`: cofinality for closed maps: every open set containing the fibre
  `f⁻¹ y` of a closed map `f` contains `f⁻¹ V` for an open `V ∋ y`;
* `finite_fibre_comap`: for a finite algebra map `φ : A → B` with `A` of finite type, the point map
  `AffPt.comap φ : AffPt B → AffPt A` has finite fibres.
-/

noncomputable section

open Set Topology CategoryTheory Function StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (k : Type) [Field k]

/-- **Vanishing restricts to smaller subsets.** -/
theorem restrict_zero_mono {X : TopCat.{0}} {S S' : Set X} (h : S ⊆ S') {m : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj X) m)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclU S')) m c = 0) :
    ConstCoh.Hmap k (TopCat.toSSet.map (inclU S)) m c = 0 := by
  let ι : TopCat.of S ⟶ TopCat.of S' := TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩
  have heq : inclU S = ι ≫ inclU S' := rfl
  rw [heq, Functor.map_comp, ConstCoh.Hmap_comp_apply, hc, map_zero]

/-- Cofinality of preimages for closed maps. -/
lemma exists_open_preimage_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsClosedMap f) {y : Y} {O : Set X} (hO : IsOpen O) (hyO : f ⁻¹' {y} ⊆ O) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ f ⁻¹' V ⊆ O := by
  refine ⟨(f '' Oᶜ)ᶜ, (hf _ hO.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx (hyO rfl)
  · intro x hx
    by_contra hxO
    exact hx ⟨x, hxO, rfl⟩

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Finite algebra maps have finite fibres on points. -/
theorem finite_fibre_comap [Algebra.FiniteType ℂ A] (φ : A →ₐ[ℂ] B) (hfin : (φ : A →+* B).Finite)
    (x : AffPt A) : (AffPt.comap φ ⁻¹' {x}).Finite := by
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType ℂ A)
  have hg : ((φ.comp q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin n) ℂ →+* B).Finite :=
    RingHom.Finite.comp hfin (RingHom.Finite.of_surjective _ hq)
  refine (finite_fibre_coordMap (g := φ.comp q) hg (AffPt.coordMap q x)).subset fun y hy => ?_
  have hy : AffPt.comap φ y = x := hy
  show AffPt.coordMap (φ.comp q) y = AffPt.coordMap q x
  rw [← hy]
  rfl

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
