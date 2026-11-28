module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.HomologyVanishing
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.ExactAtUnion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite homology of a union through Mayer–Vietoris

Let `k` be a field and `A`, `B` subcomplexes of a simplicial set.

* `finite_homology_sup_fg`: if `H_{n+1}(A)` and `H_n(A ∩ B)` are finite-dimensional and the image
  of `H_{n+1}(B)` in `H_{n+1}(A ∪ B)` is finitely generated, then `H_{n+1}(A ∪ B)` is
  finite-dimensional;
* `range_eq_bot_of_restr_zero`: if every cohomology class of `Y` restricts to zero along
  `f : X ⟶ Y`, then `f` induces the zero map on homology (field duality).
-/

noncomputable section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.FieldDuality StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

section sub

universe u

variable {k : Type u} [Field k] {K : SSet.{u}} (A B : K.Subcomplex) (n : ℕ)

/-- **Finite homology through Mayer–Vietoris, with a finitely generated image of `B`.** -/
theorem finite_homology_sup_fg (hA : Module.Finite k (H (Ch k (A : SSet.{u})) (n + 1)))
    (hB : (LinearMap.range (Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B))
      (ModuleCat.of k k)) (n + 1))).FG)
    (hI : Module.Finite k (H (Ch k ((A ⊓ B : K.Subcomplex) : SSet.{u})) n)) :
    Module.Finite k (H (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})) (n + 1)) := by
  set R := mvImages (k := k) A B n
  have hR : R.FG := (fg_range _).sup hB
  have : Module.Finite k R := Module.Finite.iff_fg.2 hR
  obtain ⟨ψ, hψ⟩ := exists_factor_mod (Tmap A B n) (R.mkQ ∘ₗ Phi0 A B n) fun p hp => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact phi0_mem_range A B n p hp
  have hsurj : Function.Surjective ψ := fun q => by
    obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective R q
    obtain ⟨p, rfl⟩ := Phi0_surjective A B n h
    exact ⟨_, hψ p⟩
  have : Module.Finite k (_ ⧸ R) := Module.Finite.of_surjective ψ hsurj
  exact Module.Finite.of_submodule_quotient R

/-- **Vanishing restrictions kill the homology image.** -/
lemma range_eq_bot_of_restr_zero {X Y : SSet.{u}} (f : X ⟶ Y) (m : ℕ)
    (h : ∀ c : ConstCoh.H k Y m, ConstCoh.Hmap k f m c = 0) :
    LinearMap.range (Hmap (SSet.chainComplexMap f (ModuleCat.of k k)) m) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_bot, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  obtain ⟨c, rfl⟩ := (dualityEquiv (Ch k Y) m).surjective φ
  rw [← dual_Hmap, h c, LinearEquiv.map_zero, LinearMap.zero_apply]

end sub

variable {k : Type} [Field k] {T : TopCat.{0}}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
