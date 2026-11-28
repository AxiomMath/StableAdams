module

public import StableAdams.Topology.Homotopy.Suspension.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.NorthPoleCollapse
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Sphere.CubeQuotient.NorthPole
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite smashes of positive-dimensional Euclidean spheres
-/

open Topology Metric
open scoped unitInterval Topology.Homotopy

namespace StableAdams.AlgebraicPermutativeCategories

/-- The pointed-smash relation on a product: two tuples are identified when equal or when both have
some coordinate at the basepoint. -/
def smashSetoid {ι : Type*} (X : ι → Type*) (x₀ : ∀ i, X i) : Setoid (∀ i, X i) where
  r a b := a = b ∨ ((∃ i, a i = x₀ i) ∧ ∃ i, b i = x₀ i)
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨h.2, h.1⟩),
    fun h₁ h₂ => by
      rcases h₁ with rfl | ⟨hx, hy⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩⟩

/-- The finite pointed smash `⋀ᵢ Xᵢ` as the quotient of the product by the tuples with a basepoint
coordinate. -/
abbrev FinSmash {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] (x₀ : ∀ i, X i) :=
  Quotient (smashSetoid X x₀)

/-- The basepoint of `Sph d`, the last pole. -/
noncomputable def spherePole (d : ℕ) : Sph d := ⟨northPole d, by simpa [Sph] using norm_northPole d⟩

namespace SphereSmash

variable {r : ℕ} (e : Fin r → ℕ)

variable {M : ℕ} (β : (Σ j, Fin (e j + 1)) ≃ Fin (M + 1))

/-- The block decomposition `I^{M+1} ≃ₜ ∏_j I^{d_j}`. -/
noncomputable def blk : (Fin (M + 1) → I) ≃ₜ ∀ j, Fin (e j + 1) → I where
  toFun y j k := y (β ⟨j, k⟩)
  invFun z i := z (β.symm i).1 (β.symm i).2
  left_inv y := funext fun i => by
    show y (β (β.symm i)) = y i
    rw [Equiv.apply_symm_apply]
  right_inv z := funext fun j => funext fun k => by
    show (fun s : Σ j, Fin (e j + 1) => z s.1 s.2) (β.symm (β ⟨j, k⟩)) = z j k
    rw [Equiv.symm_apply_apply]
  continuous_toFun := continuous_pi fun j => continuous_pi fun k => continuous_apply _
  continuous_invFun := continuous_pi fun i => (continuous_apply _).comp (continuous_apply _)

lemma blk_apply (y : Fin (M + 1) → I) (j : Fin r) (k : Fin (e j + 1)) : blk e β y j k = y (β ⟨j, k⟩) := rfl

lemma mem_boundary_iff (y : Fin (M + 1) → I) :
    y ∈ Cube.boundary (Fin (M + 1)) ↔ ∃ j, blk e β y j ∈ Cube.boundary (Fin (e j + 1)) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨⟨j, k⟩, rfl⟩ := β.surjective i
    exact ⟨j, k, by rw [blk_apply]; exact hi⟩
  · rintro ⟨j, k, hk⟩
    rw [blk_apply] at hk
    exact ⟨β ⟨j, k⟩, hk⟩

end SphereSmash

open SphereSmash in
/-- If the coordinate blocks
`Fin (e_j + 1)` are concatenated to `Fin (M + 1)` by `β`, the smash `⋀_j S^{e_j+1}` is pointedly
homeomorphic to `S^{M+1}`; the homeomorphism sends the class of the block tuple of cube points to
the image of the concatenated cube point. -/
theorem sphere_smash_block {r : ℕ} (e : Fin r → ℕ) {M : ℕ} (β : (Σ j, Fin (e j + 1)) ≃ Fin (M + 1)) :
    ∃ h : FinSmash (fun j => Sph (e j + 1)) (fun j => spherePole (e j + 1)) ≃ₜ Sph (M + 1),
      h (Quotient.mk _ fun j => spherePole (e j + 1)) = spherePole (M + 1) ∧
      ∀ y : Fin (M + 1) → I,
        h (Quotient.mk _ fun j => StableAdams.NorthPoleCubeCollapse.northCubeToSphere (e j + 1) (blk e β y j)) =
          StableAdams.NorthPoleCubeCollapse.northCubeToSphere (M + 1) y := by
  classical
  choose qs hqs hqbd hqpt hqeq using fun j => euclidean_cube_quotient (e j)
  obtain ⟨Q, hQ, hQbd, -, hQeq⟩ := euclidean_cube_quotient M
  -- the block quotient map
  let π : (∀ j, Fin (e j + 1) → I) → ∀ j, Sph (e j + 1) := fun y j => qs j (Quotient.mk _ (y j))
  have hπc : Continuous π := continuous_pi fun j =>
    (qs j).continuous.comp (continuous_quotient_mk'.comp (continuous_apply j))
  have hπs : Function.Surjective π := by
    intro a
    choose y hy using fun j => (qs j).surjective (a j)
    choose z hz using fun j => Quotient.exists_rep (y j)
    exact ⟨z, funext fun j => by simp only [π, hz, hy]⟩
  have hπq : IsQuotientMap π := (hπc.isClosedMap).isQuotientMap hπc hπs
  have hπ_eq : ∀ y y', π y = π y' ↔ ∀ j, y j = y' j ∨
      (y j ∈ Cube.boundary (Fin (e j + 1)) ∧ y' j ∈ Cube.boundary (Fin (e j + 1))) := by
    intro y y'
    simp only [π]
    rw [funext_iff]
    exact forall_congr' fun j => (qs j).injective.eq_iff.trans (hqeq j _ _)
  -- the concatenated cube map
  let G : (∀ j, Fin (e j + 1) → I) → Sph (M + 1) := fun y => Q (Quotient.mk _ ((blk e β).symm y))
  have hGc : Continuous G := Q.continuous.comp (continuous_quotient_mk'.comp (blk e β).symm.continuous)
  have hbd : ∀ y, (∃ j, y j ∈ Cube.boundary (Fin (e j + 1))) → (blk e β).symm y ∈ Cube.boundary (Fin (M + 1)) := by
    intro y hy
    rw [mem_boundary_iff e β, Homeomorph.apply_symm_apply]; exact hy
  have hfac : Function.FactorsThrough G π := by
    intro y y' h
    rw [hπ_eq] at h
    by_cases hall : ∀ j, y j = y' j
    · rw [funext hall]
    · simp only [not_forall] at hall
      obtain ⟨j, hj⟩ := hall
      have hj' := (h j).resolve_left hj
      exact congrArg Q (Quotient.sound (Or.inr ⟨hbd y ⟨j, hj'.1⟩, hbd y' ⟨j, hj'.2⟩⟩))
  let H : C(∀ j, Sph (e j + 1), Sph (M + 1)) := IsQuotientMap.lift (f := ⟨π, hπc⟩) hπq ⟨G, hGc⟩ hfac
  have hH : ∀ y, H (π y) = G y := fun y => DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨π, hπc⟩) hπq ⟨G, hGc⟩ hfac) y
  have hpole : ∀ y, G y ∈ ({spherePole (M + 1)} : Set _) ↔ ∃ j, y j ∈ Cube.boundary (Fin (e j + 1)) := by
    intro y
    have hz : (fun _ => (0 : I)) ∈ Cube.boundary (Fin (M + 1)) := ⟨0, Or.inl rfl⟩
    have hQ0 : Q (Quotient.mk _ (fun _ => 0)) = spherePole (M + 1) := Subtype.ext (hQbd _ hz)
    rw [Set.mem_singleton_iff, ← hQ0]
    simp only [G]
    have hb : (∃ j, y j ∈ Cube.boundary (Fin (e j + 1))) ↔ (blk e β).symm y ∈ Cube.boundary (Fin (M + 1)) := by
      rw [mem_boundary_iff e β, Homeomorph.apply_symm_apply]
    rw [Q.injective.eq_iff, hb, hQeq]
    constructor
    · rintro (h | ⟨h, -⟩)
      · rw [h]; exact hz
      · exact h
    · intro h; exact Or.inr ⟨h, hz⟩
  have hsing : ∀ j (z : Fin (e j + 1) → I), qs j (Quotient.mk _ z) = spherePole (e j + 1) ↔
      z ∈ Cube.boundary (Fin (e j + 1)) := by
    intro j z
    have hz : (fun _ => (0 : I)) ∈ Cube.boundary (Fin (e j + 1)) := ⟨0, Or.inl rfl⟩
    have hq0 : qs j (Quotient.mk _ (fun _ => 0)) = spherePole (e j + 1) := Subtype.ext (hqbd j _ hz)
    rw [← hq0, (qs j).injective.eq_iff, hqeq]
    constructor
    · rintro (h | ⟨h, -⟩)
      · rw [h]; exact hz
      · exact h
    · intro h; exact Or.inr ⟨h, hz⟩
  have hwedge : ∀ a : ∀ j, Sph (e j + 1), (∃ j, a j = spherePole (e j + 1)) ↔ H a = spherePole (M + 1) := by
    intro a
    obtain ⟨y, rfl⟩ := hπs a
    rw [hH, ← Set.mem_singleton_iff, hpole]
    exact exists_congr fun j => hsing j (y j)
  -- descend to the smash
  let h' : FinSmash (fun j => Sph (e j + 1)) (fun j => spherePole (e j + 1)) → Sph (M + 1) :=
    Quotient.lift H fun a b hab => by
      rcases hab with rfl | ⟨ha, hb⟩
      · rfl
      · rw [(hwedge a).1 ha, (hwedge b).1 hb]
  have hc : Continuous h' := continuous_quot_lift _ H.continuous
  have hinj : Function.Injective h' := by
    intro A B hAB
    induction A using Quotient.ind with | _ a => ?_
    induction B using Quotient.ind with | _ b => ?_
    change H a = H b at hAB
    obtain ⟨y, rfl⟩ := hπs a
    obtain ⟨y', rfl⟩ := hπs b
    rw [hH, hH] at hAB
    have := Quotient.exact (Q.injective hAB)
    rcases this with h | ⟨h1, h2⟩
    · rw [(blk e β).symm.injective h]
    · apply Quotient.sound
      refine Or.inr ⟨(hwedge _).2 ?_, (hwedge _).2 ?_⟩
      · rw [hH, ← Set.mem_singleton_iff, hpole, ← Homeomorph.apply_symm_apply (blk e β) y]
        exact (mem_boundary_iff e β _).1 h1
      · rw [hH, ← Set.mem_singleton_iff, hpole, ← Homeomorph.apply_symm_apply (blk e β) y']
        exact (mem_boundary_iff e β _).1 h2
  have hsurj : Function.Surjective h' := by
    intro w
    obtain ⟨c, rfl⟩ := Q.surjective w
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    refine ⟨Quotient.mk _ (π (blk e β x)), ?_⟩
    change H (π (blk e β x)) = _
    rw [hH]
    simp only [G, Homeomorph.symm_apply_apply]
  let h := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h' ⟨hinj, hsurj⟩) hc
  refine ⟨h, ?_, fun y => ?_⟩
  · change H (fun j => spherePole (e j + 1)) = _
    exact (hwedge _).1 ⟨(β.symm 0).1, rfl⟩
  · change H (fun j => StableAdams.NorthPoleCubeCollapse.northCubeToSphere (e j + 1) (blk e β y j)) = _
    have : (fun j => StableAdams.NorthPoleCubeCollapse.northCubeToSphere (e j + 1) (blk e β y j)) = π (blk e β y) :=
      funext fun j => (hqs j _).symm
    rw [this, hH]
    simp only [G, Homeomorph.symm_apply_apply]
    exact hQ y

/-- For `r > 0` and positive dimensions
`d_j = e_j + 1`, a pointed homeomorphism `S^{d₁} ∧ ⋯ ∧ S^{d_r} ≃ S^{d₁ + ⋯ + d_r}` obtained from the
cube quotients by concatenating coordinate blocks (along `finSigmaFinEquiv`). -/
theorem finite_euclidean_sphere_smash_homeomorphism {r : ℕ} (hr : 0 < r) (e : Fin r → ℕ) (D : ℕ)
    (hD : D = ∑ j, (e j + 1)) :
    ∃ h : FinSmash (fun j => Sph (e j + 1)) (fun j => spherePole (e j + 1)) ≃ₜ Sph D,
      h (Quotient.mk _ fun j => spherePole (e j + 1)) = spherePole D := by
  obtain ⟨M, rfl⟩ : ∃ M, D = M + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rw [hD]
    exact (Finset.sum_pos (fun j _ => Nat.succ_pos _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩).ne'
  obtain ⟨h, h0, -⟩ := sphere_smash_block e (finSigmaFinEquiv.trans (finCongr hD.symm))
  exact ⟨h, h0⟩

/-- `(S²)^{∧ i} ≃ S^{2i}` for `i > 0`, with
the last poles as basepoints. -/
theorem sphere_two_smash_pow {i : ℕ} (hi : 0 < i) :
    ∃ h : FinSmash (fun _ : Fin i => Sph 2) (fun _ => spherePole 2) ≃ₜ Sph (2 * i),
      h (Quotient.mk _ fun _ => spherePole 2) = spherePole (2 * i) :=
  finite_euclidean_sphere_smash_homeomorphism hi (fun _ => 1) (2 * i) (by simp [mul_comm])

end StableAdams.AlgebraicPermutativeCategories
