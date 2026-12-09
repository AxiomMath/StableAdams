module

public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.TruncatedHomotopy
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coskeleta of Kan complexes are Kan

**Theorem** (`kanComplex_cosk_trunc`). If `Z` is a Kan complex, then for every `n` the coskeleton
`cosk n (tr n Z)` of its `n`-truncation is a Kan complex.

Write `u : Z ⟶ cosk n (tr n Z)` for the unit of `truncation n ⊣ cosk n`. Its components in degrees
`k ≤ n` are bijective (`bijective_unit_app`): truncating `u` gives the inverse of the counit,
which is an isomorphism. Let `Λ[m+1, i] ⟶ cosk n (tr n Z)` be a horn.
* If `m ≤ n`, its faces `Δ[m] ⟶ cosk n (tr n Z)` lift uniquely through `u` to a compatible family
  in `Z` (uniqueness in degree `m - 1 ≤ n` transports compatibility). A filler in `Z`, composed
  with `u`, fills the horn.
* If `m > n`, the horn contains every simplex of `Δ[m+1]` of dimension `≤ n`
  (`horn_obj_eq_univ`), so the truncated inclusion `tr n Λ[m+1, i] ⟶ tr n Δ[m+1]` is an
  isomorphism and the horn extends through the adjunction.

Consequently the coskeletal ♮-test (`Pro.CoskWeq`) applies with the targets
`cosk n (tr n Z)` for every Kan complex `Z`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace CoskTest

variable {n : ℕ} (Z : SSet.{u})

/-- The unit `Z ⟶ cosk n (tr n Z)`. -/
abbrev unitC (n : ℕ) : Z ⟶ (coskT n).obj ((SimplicialObject.truncation n).obj Z) :=
  (adj n).unit.app Z

/-- **The unit is bijective in degrees `≤ n`.** -/
lemma bijective_unit_app {k : ℕ} (hk : k ≤ n) :
    Function.Bijective ((unitC Z n).app (op ⦋k⦌)) := by
  have hc : IsIso ((adj n).counit.app ((SimplicialObject.truncation n).obj Z)) := inferInstance
  have h : IsIso ((SimplicialObject.truncation n).map (unitC Z n)) := by
    have e := (adj n).left_triangle_components Z
    have : IsIso ((SimplicialObject.truncation n).map (unitC Z n) ≫
        (adj n).counit.app ((SimplicialObject.truncation n).obj Z)) := by
      rw [e]; infer_instance
    exact IsIso.of_isIso_comp_right _ ((adj n).counit.app ((SimplicialObject.truncation n).obj Z))
  have h' : IsIso (((SimplicialObject.truncation n).map (unitC Z n)).app
      (op ⟨⦋k⦌, by simpa using hk⟩)) := inferInstance
  exact (isIso_iff_bijective _).1 h'

variable {Z}

lemma unitC_comp_injective {k : ℕ} (hk : k ≤ n) {a b : Δ[k] ⟶ Z}
    (h : a ≫ unitC Z n = b ≫ unitC Z n) : a = b := by
  apply yonedaEquiv.injective
  have := congrArg yonedaEquiv h
  rw [yonedaEquiv_comp, yonedaEquiv_comp] at this
  exact (bijective_unit_app Z hk).1 this

lemma unitC_comp_surjective {k : ℕ} (hk : k ≤ n)
    (f : Δ[k] ⟶ (coskT n).obj ((SimplicialObject.truncation n).obj Z)) :
    ∃ g : Δ[k] ⟶ Z, g ≫ unitC Z n = f := by
  obtain ⟨z, hz⟩ := (bijective_unit_app Z hk).2 (yonedaEquiv f)
  refine ⟨yonedaEquiv.symm z, yonedaEquiv.injective ?_⟩
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hz]

/-- The truncated horn inclusion is an isomorphism when all simplices of dimension `≤ n` lie in
the horn. -/
lemma isIso_trunc_horn_ι {m : ℕ} (i : Fin (m + 2)) (hm : n < m) :
    IsIso ((SimplicialObject.truncation n).map (Λ[m + 1, i] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι) := by
  suffices h : ∀ c, IsIso (((SimplicialObject.truncation n).map
      (Λ[m + 1, i] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι).app c) from
    NatIso.isIso_of_isIso_app _
  intro c
  obtain ⟨⟨k, hk⟩⟩ := c
  rw [isIso_iff_bijective]
  refine ⟨fun x y hxy => Subtype.ext hxy, fun x => ?_⟩
  have hx : x ∈ (horn.{u} (m + 1) i).obj (op ⦋k.len⦌) := by
    rw [horn_obj_eq_univ i k.len (by
      have : k.len ≤ n := hk
      lia)]
    trivial
  exact ⟨⟨x, hx⟩, rfl⟩

variable (Z) in
/-- **Coskeleta of Kan complexes are Kan.** -/
theorem kanComplex_cosk_trunc [KanComplex Z] (n : ℕ) :
    KanComplex ((coskT n).obj ((SimplicialObject.truncation n).obj Z)) := by
  rw [KanComplex.iff]
  intro m i f hf
  by_cases hm : m ≤ n
  · choose g hg using fun j (hj : j ≠ i) => unitC_comp_surjective hm (f j hj)
    have hg' : horn.IsCompatible g := by
      obtain _ | m := m
      · trivial
      · intro j k hj hk hjk
        refine unitC_comp_injective (n := n) (k := m) (by omega) ?_
        rw [Category.assoc, Category.assoc, hg, hg]
        exact hf j k hj hk hjk
    obtain ⟨φ, hφ⟩ := hg'.exists_lift_of_kanComplex
    refine ⟨φ ≫ unitC Z n, fun j hj => ?_⟩
    rw [← Category.assoc, hφ, hg]
  · have := isIso_trunc_horn_ι (n := n) i (by lia)
    let t := hf.desc
    let φ := (adj n).homEquiv _ _
      (inv ((SimplicialObject.truncation n).map (Λ[m + 1, i]).ι) ≫ ((adj n).homEquiv _ _).symm t)
    have hφ : (Λ[m + 1, i]).ι ≫ φ = t := by
      rw [← Adjunction.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
    refine ⟨φ, fun j hj => ?_⟩
    rw [← horn.ι_ι i j hj, Category.assoc, hφ]
    exact hf.ι_desc j hj

end CoskTest

end StableAdams.EtaleHomotopyType
