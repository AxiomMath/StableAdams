module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Directed unions of group bar complexes

For a group `D` covered by a directed family of subgroups `Dᵢ`, every bar chain (with trivial
coefficients) of `D` comes from a chain of some `Dᵢ`; the induced chain maps are injective. Hence
every cycle is represented at a stage, and a stage cycle becomes a boundary in `D` exactly when it
becomes a boundary at some later stage.
-/

open CategoryTheory Finsupp groupHomology

namespace StableAdams.ArithmeticFractureSquare.DirectedUnion

universe u

variable {k : Type u} [CommRing k]

/-- The bar-chain map with trivial coefficients induced by a group homomorphism. -/
noncomputable def barMap {G H : Type u} [Group G] [Group H] (f : G →* H) :
    inhomogeneousChains (Rep.trivial k G k) ⟶ inhomogeneousChains (Rep.trivial k H k) :=
  chainsMap f (𝟙 (Rep.trivial k G k))

theorem barMap_f_apply {G H : Type u} [Group G] [Group H] (f : G →* H) (n : ℕ)
    (x : (Fin n → G) →₀ k) :
    ((barMap (k := k) f).f n).hom x = Finsupp.mapDomain (f ∘ ·) x := by
  simp only [barMap]
  exact Finsupp.mapRange_id _

theorem barMap_f_injective {G H : Type u} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (n : ℕ) : Function.Injective ((barMap (k := k) f).f n).hom := by
  intro x y h
  rw [barMap_f_apply, barMap_f_apply] at h
  exact Finsupp.mapDomain_injective hf.comp_left h

theorem barMap_comm {G H : Type u} [Group G] [Group H] (f : G →* H) (n : ℕ)
    (x : (Fin (n + 1) → G) →₀ k) :
    ((inhomogeneousChains (Rep.trivial k H k)).d (n + 1) n).hom
        (((barMap (k := k) f).f (n + 1)).hom x) =
      ((barMap (k := k) f).f n).hom (((inhomogeneousChains (Rep.trivial k G k)).d (n + 1) n).hom x) := by
  have := congrArg (fun φ => φ.hom x) ((barMap (k := k) f).comm (n + 1) n)
  simpa using this

variable {D : Type u} [Group D] {ι : Type*} [Nonempty ι] (S : ι → Subgroup D)

/-- Every bar chain of a directed union is the image of a chain of some stage. -/
theorem exists_stage (hS : Directed (· ≤ ·) S) (hcov : ∀ d, ∃ i, d ∈ S i) (n : ℕ)
    (x : (Fin n → D) →₀ k) :
    ∃ i, ∃ y : (Fin n → S i) →₀ k, ((barMap (k := k) (S i).subtype).f n).hom y = x := by
  classical
  let T : Finset D := x.support.biUnion fun t => Finset.univ.image t
  choose idx hidx using hcov
  obtain ⟨i, hi⟩ := hS.finset_le (T.image idx)
  have hT : ∀ d ∈ T, d ∈ S i := fun d hd => hi _ (Finset.mem_image_of_mem _ hd) (hidx d)
  have hsub : (x.support : Set (Fin n → D)) ⊆
      Set.range (fun t : Fin n → S i => ((S i).subtype ∘ t)) := by
    intro t ht
    refine ⟨fun j => ⟨t j, hT _ ?_⟩, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hinj : Function.Injective (fun t : Fin n → S i => ((S i).subtype ∘ t)) :=
    (Subgroup.subtype_injective _).comp_left
  refine ⟨i, Finsupp.comapDomain _ x hinj.injOn, ?_⟩
  rw [barMap_f_apply]
  exact Finsupp.mapDomain_comapDomain _ hinj x hsub

/-- Every cycle of the union is the image of a cycle of some stage. -/
theorem exists_stage_cycle (hS : Directed (· ≤ ·) S) (hcov : ∀ d, ∃ i, d ∈ S i) (n : ℕ)
    (z : (Fin (n + 1) → D) →₀ k)
    (hz : ((inhomogeneousChains (Rep.trivial k D k)).d (n + 1) n).hom z = 0) :
    ∃ i, ∃ y : (Fin (n + 1) → S i) →₀ k, ((barMap (k := k) (S i).subtype).f (n + 1)).hom y = z ∧
      ((inhomogeneousChains (Rep.trivial k (S i) k)).d (n + 1) n).hom y = 0 := by
  obtain ⟨i, y, rfl⟩ := exists_stage S hS hcov (n + 1) z
  refine ⟨i, y, rfl, ?_⟩
  apply barMap_f_injective (k := k) (S i).subtype (Subgroup.subtype_injective _) n
  rw [← barMap_comm, hz, map_zero]

/-- `directed-union-group-bar-homology`, in its chain-level form: the union is exact in degree
`n + 1` as soon as every stage is. -/
theorem exact_of_stages (hS : Directed (· ≤ ·) S) (hcov : ∀ d, ∃ i, d ∈ S i) (n : ℕ)
    (hstage : ∀ i, ∀ y : (Fin (n + 1) → S i) →₀ k,
      ((inhomogeneousChains (Rep.trivial k (S i) k)).d (n + 1) n).hom y = 0 →
        ∃ w, ((inhomogeneousChains (Rep.trivial k (S i) k)).d (n + 2) (n + 1)).hom w = y)
    (z : (Fin (n + 1) → D) →₀ k)
    (hz : ((inhomogeneousChains (Rep.trivial k D k)).d (n + 1) n).hom z = 0) :
    ∃ w, ((inhomogeneousChains (Rep.trivial k D k)).d (n + 2) (n + 1)).hom w = z := by
  obtain ⟨i, y, rfl, hy⟩ := exists_stage_cycle S hS hcov n z hz
  obtain ⟨w, rfl⟩ := hstage i y hy
  exact ⟨_, barMap_comm (k := k) (S i).subtype (n + 1) w⟩

end StableAdams.ArithmeticFractureSquare.DirectedUnion
