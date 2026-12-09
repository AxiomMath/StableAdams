module

public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.FiniteOfAcyclic
import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeZero
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechDescent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite `H⁰` and finite `H^{n+1}` over open covers

* **`finite_H0`**: over a finite field, `H⁰(Sing T; k)` is finite when finitely many points meet every path component
  (degree-`0` cocycles are constant along paths, `kerZero_joined`; `concHEquivConstCoh`);
* **`finite_H_cover`**: for an open cover `T = U ∪ V` with `H^{n+1}(U) = H^{n+1}(V) = 0` and `H^n(U ∩ V)` finite
  dimensional, `H^{n+1}(T)` is finite dimensional (`finite_H_sup` through the small-simplex weak
  equivalence).
-/

noncomputable section

open CategoryTheory Simplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SmallSimplices

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {k : Type} [Field k]

/-- **Finite `H⁰`.** -/
theorem finite_H0 [Finite k] {T : TopCat.{0}} (S : Set T) (hS : S.Finite) (hj : ∀ x : T, ∃ s ∈ S, Joined x s) :
    Finite (ConstCoh.H k (TopCat.toSSet.obj T) 0) := by
  have : Finite S := hS.to_subtype
  let f : (SheafCech.simpD k (TopCat.toSSet.obj T) 0).ker → (S → k) :=
    fun ψ s => ψ.1 (TopCat.toSSetObj₀Equiv.symm s.1)
  have hf : Function.Injective f := by
    intro ψ ψ' h
    apply Subtype.ext
    funext σ
    obtain ⟨s, hs, ⟨γ⟩⟩ := hj (TopCat.toSSetObj₀Equiv σ)
    have h1 := Artin.kerZero_joined k ψ.1 ψ.2 γ
    have h2 := Artin.kerZero_joined k ψ'.1 ψ'.2 γ
    rw [Equiv.symm_apply_apply] at h1 h2
    rw [h1, h2]
    exact congrFun h ⟨s, hs⟩
  have : Finite (SheafCech.simpD k (TopCat.toSSet.obj T) 0).ker := Finite.of_injective f hf
  have h0 : Finite (SheafCech.Resolution.concH (fun m => (TopCat.toSSet.obj T) _⦋m⦌ → k)
      (SheafCech.simpD k (TopCat.toSSet.obj T)) 0) := by
    unfold SheafCech.Resolution.concH; exact this
  exact @Finite.of_equiv _ _ h0 (SheafCech.concHEquivConstCoh k (TopCat.toSSet.obj T) 0).toEquiv

variable {T : TopCat.{0}}

/-- **Finite cohomology over a two-set open cover.** -/
theorem finite_H_cover (U V : Set T) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (h1 : ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) (n + 1), c = 0)
    (h2 : ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of V)) (n + 1), c = 0)
    (h3 : Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set T))) n)) :
    Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj T) (n + 1)) := by
  have hw := isWeak_smallSub T ({U, V} : Set (Set T)) (by
    rintro W (rfl | rfl); exacts [hU, hV]) (by
    rw [Set.sUnion_insert, Set.sUnion_singleton, hUV])
  rw [smallSub_pair] at hw
  have hI : Module.Finite k (ConstCoh.H k ((smallSub ({U} : Set (Set T)) ⊓ smallSub ({V} : Set (Set T)) :
      (TopCat.toSSet.obj T).Subcomplex) : SSet.{0}) n) := by
    rw [smallSub_inf]
    exact Module.Finite.equiv (LinearEquiv.ofBijective _
      (ConstCoh.Hmap_bijective_of_isIso k (singSubIso (U ∩ V)).inv n))
  have hsup := finite_H_sup (smallSub ({U} : Set (Set T))) (smallSub ({V} : Set (Set T))) n
    (constCoh_smallSub_eq_zero U h1) (constCoh_smallSub_eq_zero V h2) hI
  exact Module.Finite.equiv (LinearEquiv.ofBijective _
    (ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ hw (n + 1))).symm

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
