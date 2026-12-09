module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.EigenvalueTwoRank
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.HomologyDecomposition
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.AcyclicCone
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.FirstHomology
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.AbutmentBound
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.TransgressionBound
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weight one is bounded by the homotopy

Let `R` be a field of characteristic zero with `R ≅ ℚ` and `G` a connected simplicial `R`-module
whose Moore homology `H_j(N G) = π_j(U G)` is finite-dimensional in every degree. Then for every
`m ≥ 1`, **`rank_eig2_le_moore`**:

`rank eig₂(ψ², H_m(U G; R)) ≤ rank H_m(N G)`.

Proof by induction on `m` and, for fixed `m ≥ 2`, on `d = dim H₁(N G)`:

* `m = 1`: the Hurewicz bound `rank_homology_one_le`;
* `m ≥ 2`, `d = 0`: the acyclic Dold–Kan cone `mooreConeMap G` is a linear fibration with connected
  fibre `ΩG`; the transgression bound `rank_eig2_transgression` and the loop shift
  `H_{m-1}(N ΩG) ≅ H_m(N G)` (`cone_δ_bijective`) reduce to `m - 1`;
* `m ≥ 2`, `d > 0`: a cover `G ⟶ BarR R` (`exists_barR_cover`) has connected kernel `K` with
  `dim H₁(N K) < d` and `H_m(N K) ≅ H_m(N G)`; the abutment bound `rank_eig2_abutment` and
  `H_m(U BarR R) = 0` (`subsingleton_barR_homology`) reduce to `K`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet.modelCategoryQuillen

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable {R : Type u} [Field R] [CharZero R]

/-- Moore homology finite-dimensional in every degree. -/
def FinHomology (G : SimplicialObject (ModuleCat.{u} R)) : Prop :=
  ∀ j, FiniteDimensional R ((moore G).homology j)

omit [CharZero R] in
lemma rank_eig2_le_rank {M : Type u} [AddCommGroup M] [Module R M] (f : Module.End R M) :
    Module.rank R (eig2 f) ≤ Module.rank R M := Submodule.rank_le _

omit [CharZero R] in
lemma rank_eq_of_bijective {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (g : M →ₗ[R] N) (hg : Function.Bijective g) :
    Module.rank R M = Module.rank R N :=
  (LinearEquiv.ofBijective g hg).rank_eq

omit [CharZero R] in
lemma finiteDimensional_of_bijective {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (g : M →ₗ[R] N) (hg : Function.Bijective g) [FiniteDimensional R M] :
    FiniteDimensional R N :=
  Module.Finite.equiv (LinearEquiv.ofBijective g hg)

omit [CharZero R] in
lemma finiteDimensional_of_bijective' {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (g : M →ₗ[R] N) (hg : Function.Bijective g) [FiniteDimensional R N] :
    FiniteDimensional R M :=
  Module.Finite.equiv (LinearEquiv.ofBijective g hg).symm

variable (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
include hR

/-- The statement at degree `m`. -/
def WeightOneBound (m : ℕ) : Prop :=
  ∀ G : SimplicialObject (ModuleCat.{u} R), Subsingleton ((moore G).homology 0) →
    FinHomology G → Module.rank R (eig2 (psiEnd G m 2)) ≤ Module.rank R ((moore G).homology m)

omit [CharZero R] in
lemma weightOneBound_one : WeightOneBound (R := R) 1 := fun G hG _ =>
  (rank_eig2_le_rank _).trans (rank_homology_one_le hR G hG)

omit hR in
/-- The simply connected step: through the acyclic cone. -/
lemma weightOne_simply_connected (m : ℕ) (ih : WeightOneBound (R := R) (m + 1))
    (G : SimplicialObject (ModuleCat.{u} R)) (hG : Subsingleton ((moore G).homology 0))
    (hF : FinHomology G) (hG1 : Subsingleton ((moore G).homology 1)) :
    Module.rank R (eig2 (psiEnd G (m + 2) 2)) ≤ Module.rank R ((moore G).homology (m + 2)) := by
  have hφ := mooreConeMap_surjective G hG
  have : Fibration (Umap (mooreConeMap G)) := fibration_Umap_of_surjective _ hφ
  have hK := cone_kernel_connected G hG hG1
  have hS := mooreSC_shortExact hφ
  have hδ : ∀ j, Function.Bijective (hS.δ (j + 1) j rfl).hom := fun j => cone_δ_bijective G hG j
  have hKF : FinHomology (kerObj (mooreConeMap G)) := fun j => by
    have := hF (j + 1)
    exact finiteDimensional_of_bijective _ (hδ j)
  calc Module.rank R (eig2 (psiEnd G (m + 2) 2))
      ≤ Module.rank R (eig2 (psiEnd (kerObj (mooreConeMap G)) (m + 2 - 1) 2)) :=
        rank_eig2_transgression (mooreConeMap G) hφ hK hG (subsingleton_NH_mooreConeObj G) (m + 2)
          (by omega)
    _ ≤ Module.rank R ((moore (kerObj (mooreConeMap G))).homology (m + 1)) := ih _ hK hKF
    _ = Module.rank R ((moore G).homology (m + 2)) := (rank_eq_of_bijective _ (hδ (m + 1))).symm

/-- The general step: through a cover by `BarR R`, by induction on `dim H₁`. -/
lemma weightOne_step (m : ℕ) (ih : WeightOneBound (R := R) (m + 1)) :
    WeightOneBound (R := R) (m + 2) := by
  suffices h : ∀ d, ∀ G : SimplicialObject (ModuleCat.{u} R), Subsingleton ((moore G).homology 0) →
      FinHomology G → Module.finrank R ((moore G).homology 1) = d →
      Module.rank R (eig2 (psiEnd G (m + 2) 2)) ≤ Module.rank R ((moore G).homology (m + 2)) from
    fun G hG hF => h _ G hG hF rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  intro G hG hF hd
  by_cases hG1 : Subsingleton ((moore G).homology 1)
  · exact weightOne_simply_connected m ih G hG hF hG1
  obtain ⟨f, hf, h1⟩ := exists_barR_cover hG1
  have : Fibration (Umap f) := fibration_Umap_of_surjective _ hf
  have hK := cover_kernel_connected hf h1 hG
  have := hF 1
  obtain ⟨hK1, hlt⟩ := cover_kernel_finrank_lt hf h1
  have hKF : FinHomology (kerObj f) := fun j => by
    rcases j with _ | _ | k
    · exact Module.Finite.of_injective (0 : _ →ₗ[R] R) fun a b _ => Subsingleton.elim a b
    · exact hK1
    · have := hF (k + 2)
      exact finiteDimensional_of_bijective' _ (cover_kernel_bijective hf k)
  have hB0 := subsingleton_barR_homology hR (m + 2) (by omega)
  have hBar : Module.rank R (eig2 (psiEnd (BarR R) (m + 2) 2)) = 0 := by
    have : Subsingleton (eig2 (psiEnd (BarR R) (m + 2) 2)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim (α := ((UM (BarR R)).chainComplex
        (ModuleCat.of R R)).homology (m + 2)) _ _)⟩
    exact rank_subsingleton' _ _
  calc Module.rank R (eig2 (psiEnd G (m + 2) 2))
      ≤ Module.rank R (eig2 (psiEnd (BarR R) (m + 2) 2)) +
          Module.rank R (eig2 (psiEnd (kerObj f) (m + 2) 2)) :=
        rank_eig2_abutment f hf hK subsingleton_moore_barR_homology_zero (m + 2) (by omega)
    _ = Module.rank R (eig2 (psiEnd (kerObj f) (m + 2) 2)) := by rw [hBar, zero_add]
    _ ≤ Module.rank R ((moore (kerObj f)).homology (m + 2)) :=
        ihd _ (hd ▸ hlt) _ hK hKF rfl
    _ = Module.rank R ((moore G).homology (m + 2)) :=
        rank_eq_of_bijective _ (cover_kernel_bijective hf m)

/-- **Weight one is bounded by the homotopy**: for a connected simplicial module `G` over
`R ≅ ℚ` with finite-dimensional Moore homology, `rank eig₂(ψ², H_m(U G)) ≤ rank H_m(N G)` for
`m ≥ 1`. -/
theorem rank_eig2_le_moore (m : ℕ) (hm : 1 ≤ m) : WeightOneBound (R := R) m := by
  induction m, hm using Nat.le_induction with
  | base => exact weightOneBound_one hR
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact weightOne_step hR k ih

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
