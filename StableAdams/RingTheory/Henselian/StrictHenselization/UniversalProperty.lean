module

public import Mathlib.RingTheory.Henselian
public import StableAdams.RingTheory.Henselian.StrictHenselization.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The universal property of the strict henselization

Let `B` be a henselian local `A`-algebra with an `A`-algebra map `β : B → Ω` whose kernel is the
maximal ideal of `B` (a "pointed" henselian local `A`-algebra), and assume the image of `β`
contains the image of the point `Φ` (for instance, `B` strictly henselian: see
`Residue.lean`). Then there is a **unique** `A`-algebra map `h : Sh A Ω → B` with `β ∘ h = Φ`
(`existsUnique_lift`).

Stagewise: a standard étale pair `P = A[X]_g/(f)` with point `φ` has a unique `A`-algebra map
to `B` over `Ω`. The image of `X` is the Hensel lift of a preimage of `φ(X)`, and it is unique
because `f'` is a unit there (`stage_lift_unique`, Stacks 06RR).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]
variable {B : Type u} [CommRing B] [HenselianLocalRing B] [Algebra A B] (β : B →ₐ[A] Ω)
  (hβ : ∀ b, β b = 0 ↔ b ∈ maximalIdeal B)

include hβ in
lemma isUnit_of_β_ne_zero {b : B} (h : β b ≠ 0) : IsUnit b := by
  by_contra hb
  exact h ((hβ b).mpr ((mem_maximalIdeal b).mpr hb))

include hβ in
/-- **Uniqueness of stage lifts.** -/
theorem stage_lift_unique (N : PtNbhd A Ω) (h₁ h₂ : N.P.Ring →ₐ[A] B)
    (e₁ : ∀ y, β (h₁ y) = N.φ y) (e₂ : ∀ y, β (h₂ y) = N.φ y) : h₁ = h₂ := by
  apply StandardEtalePair.hom_ext
  have hX := StandardEtalePair.hasMap_X (P := N.P)
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := N.P.f.map (algebraMap A B))
    ?_ ?_ ?_ ?_
  · rw [eval_map, ← aeval_def, aeval_algHom_apply, hX.1, map_zero]
  · rw [eval_map, ← aeval_def, aeval_algHom_apply, hX.1, map_zero]
  · intro hu
    have := hu.map β
    rw [map_sub, e₁, e₂, sub_self] at this
    exact not_isUnit_zero this
  · rw [derivative_map, eval_map, ← aeval_def, aeval_algHom_apply]
    exact hX.isUnit_derivative_f.map h₁

include hβ in
/-- **Existence of stage lifts.** -/
theorem exists_stage_lift (N : PtNbhd A Ω) (hN : N.φ N.P.X ∈ Set.range β) :
    ∃ h : N.P.Ring →ₐ[A] B, ∀ y, β (h y) = N.φ y := by
  obtain ⟨b₀, hb₀⟩ := hN
  have hX := StandardEtalePair.hasMap_X (P := N.P)
  have hβa : ∀ (b : B) (q : A[X]), β (aeval b q) = aeval (β b) q := fun b q =>
    (aeval_algHom_apply β b q).symm
  have hφa : ∀ q : A[X], N.φ (aeval N.P.X q) = aeval (N.φ N.P.X) q := fun q =>
    (aeval_algHom_apply N.φ N.P.X q).symm
  have h₀ : (N.P.f.map (algebraMap A B)).eval b₀ ∈ maximalIdeal B := by
    rw [eval_map, ← aeval_def, ← hβ, hβa, hb₀, ← hφa, hX.1, map_zero]
  have h₁ : IsUnit ((derivative (N.P.f.map (algebraMap A B))).eval b₀) := by
    rw [derivative_map, eval_map, ← aeval_def]
    refine isUnit_of_β_ne_zero β hβ ?_
    rw [hβa, hb₀, ← hφa]
    exact (hX.isUnit_derivative_f.map N.φ).ne_zero
  obtain ⟨b, hb, hbb₀⟩ := HenselianLocalRing.is_henselian _ ((N.P.monic_f).map _) b₀ h₀ h₁
  have hbβ : β b = N.φ N.P.X := by
    rw [← hb₀, ← sub_eq_zero, ← map_sub]; exact (hβ _).mpr hbb₀
  have hmap : N.P.HasMap b := by
    refine ⟨?_, ?_⟩
    · rw [aeval_def, eval₂_eq_eval_map]; exact hb
    · refine isUnit_of_β_ne_zero β hβ ?_
      rw [hβa, hbβ, ← hφa]
      exact (hX.2.map N.φ).ne_zero
  refine ⟨N.P.lift b hmap, fun y => ?_⟩
  have : β.comp (N.P.lift b hmap) = N.φ := StandardEtalePair.hom_ext (by simp [hbβ])
  exact congrArg (fun g => g y) this

variable {β}

include hβ in
/-- **The universal property of the strict henselization.** For a henselian local `A`-algebra `B`
with a point `β` (kernel the maximal ideal) whose image contains the image of `Φ`, there is a
unique `A`-algebra map `Sh A Ω → B` over `Ω`. -/
theorem existsUnique_lift (hΦ : ∀ x : Sh A Ω, Φ x ∈ Set.range β) :
    ∃! h : Sh A Ω →ₐ[A] B, ∀ x, β (h x) = Φ x := by
  have hN : ∀ N : PtNbhd A Ω, N.φ N.P.X ∈ Set.range β := fun N => by
    rw [← Φ_toSh]; exact hΦ _
  choose lift hlift using fun N => exists_stage_lift β hβ N (hN N)
  let c : Cocone (diagram A Ω) :=
    { pt := CommRingCat.of B
      ι := { app := fun N => CommRingCat.ofHom (lift N).toRingHom
             naturality := fun M N f => by
               ext y
               have := stage_lift_unique β hβ M ((lift N).comp f.u) (lift M)
                 (fun y => by simp [hlift, f.comm]) (hlift M)
               exact (congrArg (fun g => g y) this) } }
  let hr : Sh A Ω →+* B := (colimit.desc (diagram A Ω) c).hom
  have hrN : ∀ N y, hr (toSh N y) = lift N y := fun N y =>
    congrArg (fun g => g.hom y) (colimit.ι_desc c N)
  let h : Sh A Ω →ₐ[A] B :=
    { hr with
      commutes' := fun a => by
        change hr (algebraMap A (Sh A Ω) a) = _
        rw [algebraMap_eq N₀, hrN]
        exact (lift N₀).commutes a }
  refine ⟨h, fun x => ?_, fun h' hh' => ?_⟩
  · obtain ⟨N, y, rfl⟩ := exists_stage x
    change β (hr (toSh N y)) = _
    rw [hrN, hlift, Φ_toSh]
  · let toShA : ∀ N : PtNbhd A Ω, N.P.Ring →ₐ[A] Sh A Ω := fun N =>
      { toSh N with commutes' := fun a => (algebraMap_eq N a).symm }
    have hstage : ∀ N, h'.comp (toShA N) = lift N := fun N =>
      stage_lift_unique β hβ N _ _ (fun y => by simp [toShA, hh', Φ_toSh]) (hlift N)
    apply AlgHom.coe_ringHom_injective
    have : (CommRingCat.ofHom h'.toRingHom : Sh A Ω ⟶ CommRingCat.of B) =
        colimit.desc (diagram A Ω) c := by
      refine colimit.hom_ext fun N => ?_
      rw [colimit.ι_desc]
      ext y
      exact congrArg (fun g => g y) (hstage N)
    exact congrArg CommRingCat.Hom.hom this

end StrictHenselization

end StableAdams.EtaleHomotopyType
