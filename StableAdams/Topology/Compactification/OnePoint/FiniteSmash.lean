module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.CompactifiedRepresentation
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The smash map of one-point compactifications

For a finite family of locally compact Hausdorff spaces `X t`, the **smash map**
`ptSmash : ∏_t X_t⁺ → (∏_t X_t)⁺`, `(x_t)_t ↦ (x_t)_t` if every coordinate is finite and `∞` otherwise, is:

* `ptSmash_coe`, `ptSmash_eq_infty_iff`: it sends exactly the fat wedge (some coordinate at `∞`) to the basepoint;
* **`continuous_ptSmash`**: continuous;
* `ptSmash_surjective` (`ι` nonempty) and **`ptSmash_eq_iff`**: it identifies exactly the points of the fat wedge and
  nothing else.

`csSmashN : ∏_t (ℂ^{i_t})⁺ → (∏_t ℂ^{i_t})⁺` is the smash map for the even spheres `𝕊^{i} = (ℂ^{i})⁺` of the
general-linear rigid model.
-/

open Topology Filter Set OnePoint

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {ι : Type} [Fintype ι] {X : ι → Type}

open Classical in
/-- **The smash map** `∏_t X_t⁺ → (∏_t X_t)⁺`. -/
def ptSmash (p : ∀ t, OnePoint (X t)) : OnePoint (∀ t, X t) :=
  if h : ∀ t, p t ≠ ∞ then
    (((fun t => Classical.choose (ne_infty_iff_exists.1 (h t))) : ∀ t, X t) : OnePoint (∀ t, X t))
  else ∞

theorem ptSmash_coe (x : ∀ t, X t) : ptSmash (fun t => (x t : OnePoint (X t))) = (x : OnePoint (∀ t, X t)) := by
  have h : ∀ t, ((x t : OnePoint (X t))) ≠ ∞ := fun t => coe_ne_infty _
  unfold ptSmash
  split_ifs with h'
  · congr 1
    funext t
    exact coe_injective (Classical.choose_spec (ne_infty_iff_exists.1 (h' t)))
  · exact absurd h h'

theorem ptSmash_of_infty {p : ∀ t, OnePoint (X t)} (h : ∃ t, p t = ∞) : ptSmash p = ∞ := by
  unfold ptSmash
  split_ifs with h'
  · obtain ⟨t, ht⟩ := h
    exact absurd ht (h' t)
  · rfl

omit [Fintype ι] in
theorem exists_coe_of_ne {p : ∀ t, OnePoint (X t)} (h : ∀ t, p t ≠ ∞) :
    ∃ x : ∀ t, X t, p = fun t => (x t : OnePoint (X t)) :=
  ⟨fun t => Classical.choose (ne_infty_iff_exists.1 (h t)),
    funext fun t => (Classical.choose_spec (ne_infty_iff_exists.1 (h t))).symm⟩

/-- **The smash map sends exactly the fat wedge to the basepoint.** -/
theorem ptSmash_eq_infty_iff (p : ∀ t, OnePoint (X t)) : ptSmash p = ∞ ↔ ∃ t, p t = ∞ := by
  refine ⟨fun hp => ?_, ptSmash_of_infty⟩
  by_contra h
  simp only [not_exists] at h
  obtain ⟨x, rfl⟩ := exists_coe_of_ne h
  rw [ptSmash_coe] at hp
  exact coe_ne_infty _ hp

/-- **The smash map identifies exactly the fat wedge.** -/
theorem ptSmash_eq_iff (p q : ∀ t, OnePoint (X t)) :
    ptSmash p = ptSmash q ↔ p = q ∨ ((∃ t, p t = ∞) ∧ ∃ t, q t = ∞) := by
  constructor
  · intro hpq
    by_cases hp : ∃ t, p t = ∞
    · exact Or.inr ⟨hp, (ptSmash_eq_infty_iff q).1 (hpq.symm.trans ((ptSmash_eq_infty_iff p).2 hp))⟩
    · by_cases hq : ∃ t, q t = ∞
      · exact absurd ((ptSmash_eq_infty_iff p).1 (hpq.trans ((ptSmash_eq_infty_iff q).2 hq))) hp
      · simp only [not_exists] at hp hq
        obtain ⟨x, rfl⟩ := exists_coe_of_ne hp
        obtain ⟨y, rfl⟩ := exists_coe_of_ne hq
        rw [ptSmash_coe, ptSmash_coe] at hpq
        have := coe_injective hpq
        exact Or.inl (by rw [this])
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · rw [ptSmash_of_infty hp, ptSmash_of_infty hq]

theorem ptSmash_surjective [Nonempty ι] : Function.Surjective (ptSmash (X := X)) := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨fun _ => ∞, ptSmash_of_infty ⟨Classical.arbitrary ι, rfl⟩⟩
  | coe x => exact ⟨fun t => (x t : OnePoint (X t)), ptSmash_coe x⟩

variable [∀ t, TopologicalSpace (X t)] [∀ t, LocallyCompactSpace (X t)] [∀ t, T2Space (X t)]

/-- **The smash map is continuous.** -/
theorem continuous_ptSmash : Continuous (ptSmash (X := X)) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : ∃ t, p t = ∞
  · obtain ⟨t₀, ht₀⟩ := hp
    change Tendsto ptSmash (𝓝 p) (𝓝 (ptSmash p))
    rw [ptSmash_of_infty ⟨t₀, ht₀⟩]
    refine OnePoint.le_nhds_infty.2 fun s _ hc => ?_
    rw [Filter.mem_map]
    have hK : IsClosed (((↑) : X t₀ → OnePoint (X t₀)) '' ((fun x : ∀ t, X t => x t₀) '' s)) :=
      ((hc.image (continuous_apply t₀)).image OnePoint.continuous_coe).isClosed
    have hU : {q : ∀ t, OnePoint (X t) | q t₀ ∉ ((↑) : X t₀ → OnePoint (X t₀)) '' ((fun x => x t₀) '' s)} ∈
        𝓝 p := by
      refine (hK.isOpen_compl.preimage (continuous_apply (A := fun t => OnePoint (X t)) t₀)).mem_nhds ?_
      change p t₀ ∉ _
      rw [ht₀]
      exact fun ⟨_, _, h⟩ => coe_ne_infty _ h
    refine Filter.mem_of_superset hU fun q hq => ?_
    by_cases hqi : ∃ t, q t = ∞
    · exact Or.inr (ptSmash_of_infty hqi)
    · simp only [not_exists] at hqi
      obtain ⟨x, rfl⟩ := exists_coe_of_ne hqi
      refine Or.inl ⟨x, fun hs => hq ⟨x t₀, ⟨x, hs, rfl⟩, rfl⟩, (ptSmash_coe x).symm⟩
  · simp only [not_exists] at hp
    obtain ⟨x, rfl⟩ := exists_coe_of_ne hp
    have he : IsOpenEmbedding (Pi.map fun t (y : X t) => (y : OnePoint (X t))) :=
      IsOpenEmbedding.piMap fun t => OnePoint.isOpenEmbedding_coe (X := X t)
    change Tendsto ptSmash (𝓝 (Pi.map (fun t (y : X t) => (y : OnePoint (X t))) x)) (𝓝 (ptSmash (Pi.map _ x)))
    rw [← he.map_nhds_eq, Filter.tendsto_map'_iff]
    have : (ptSmash ∘ Pi.map fun t (y : X t) => (y : OnePoint (X t))) = ((↑) : (∀ t, X t) → OnePoint _) :=
      funext ptSmash_coe
    rw [this]
    have hx := ptSmash_coe x
    exact hx ▸ OnePoint.continuous_coe.continuousAt

/-! ### The even spheres of the general-linear rigid model -/

section Spheres

variable (r : ι → ℕ)

/-- The smash `∏_t (ℂ^{r_t})⁺ → (∏_t ℂ^{r_t})⁺` of the sphere factors. -/
abbrev csSmashN : (∀ t, StableAdams.ConnectiveComplexKTheory.CS (Fin (r t))) → OnePoint (∀ t, Fin (r t) → ℂ) :=
  ptSmash (X := fun t => Fin (r t) → ℂ)

end Spheres

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
