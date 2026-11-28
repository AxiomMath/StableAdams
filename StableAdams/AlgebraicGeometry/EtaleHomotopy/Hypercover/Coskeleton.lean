module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coskeleta of étale hypercoverings are étale hypercoverings

Let `K` be a simplicial object of `Sch/X` whose degree-`0` structure map and all matching maps
are étale and surjective. Then the same holds for `cosk_n K` (`CoskEtale.etale_zero`,
`etale_matching`, ...): in degrees `m + 1 ≤ n` the matching map of `cosk_n K` is conjugate, by
isomorphisms, to that of `K` (the unit `K ⟶ cosk_n K` is an isomorphism in degrees `≤ n`), and in
degrees `m ≥ n` it is an isomorphism since `cosk_n K` is `m`-coskeletal (Stacks 018B).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace CoskEtale

variable {X : Scheme.{u}} (K : SimplicialObject (Over X)) (n : ℕ)

/-- The unit `K ⟶ cosk_n K`. -/
abbrev unit : K ⟶ (SimplicialObject.cosk n).obj K := (SimplicialObject.coskAdj n).unit.app K

instance isIso_truncation_unit : IsIso ((SimplicialObject.truncation n).map (unit K n)) := by
  have h := (SimplicialObject.coskAdj n).left_triangle_components K
  have : IsIso ((SimplicialObject.truncation n).map (unit K n) ≫
      (SimplicialObject.coskAdj n).counit.app ((SimplicialObject.truncation n).obj K)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((SimplicialObject.coskAdj n).counit.app _)

lemma isIso_unit_app {k : ℕ} (hk : k ≤ n) : IsIso ((unit K n).app (op ⦋k⦌)) :=
  inferInstanceAs (IsIso (((SimplicialObject.truncation n).map (unit K n)).app (op ⟨⦋k⦌, hk⟩)))

lemma isIso_unit_app_left {k : ℕ} (hk : k ≤ n) : IsIso ((unit K n).app (op ⦋k⦌)).left := by
  have := isIso_unit_app K n hk
  exact inferInstanceAs (IsIso ((Over.forget X).map ((unit K n).app (op ⦋k⦌))))

lemma isIso_truncation_unit' {m : ℕ} (hm : m ≤ n) :
    IsIso ((SimplicialObject.truncation m).map (unit K n)) := by
  have : ∀ x, IsIso (((SimplicialObject.truncation m).map (unit K n)).app x) := by
    rintro ⟨⟨⟨k⟩, hk⟩⟩
    change k ≤ m at hk
    exact isIso_unit_app K n (hk.trans hm)
  exact NatIso.isIso_of_isIso_app _

lemma unit_matching (m : ℕ) :
    ((unit K n).app (op ⦋m + 1⦌)).left ≫ matchingHom ((SimplicialObject.cosk n).obj K) m =
      matchingHom K m ≫ (((SimplicialObject.cosk m).map (unit K n)).app (op ⦋m + 1⦌)).left := by
  have h := (SimplicialObject.coskAdj m).unit.naturality (unit K n)
  exact (Over.comp_left ..).symm.trans ((congrArg (fun z => (z.app (op ⦋m + 1⦌)).left) h).trans
    (Over.comp_left ..))

variable [Etale (K.obj (op ⦋0⦌)).hom] [Surjective (K.obj (op ⦋0⦌)).hom]
  [∀ m, Etale (matchingHom K m)] [∀ m, Surjective (matchingHom K m)]

instance isIso_unit_zero : IsIso ((unit K n).app (op ⦋0⦌)).left :=
  isIso_unit_app_left K n (Nat.zero_le n)

lemma hom_zero : (((SimplicialObject.cosk n).obj K).obj (op ⦋0⦌)).hom =
    inv ((unit K n).app (op ⦋0⦌)).left ≫ (K.obj (op ⦋0⦌)).hom := by
  have := isIso_unit_app_left K n (Nat.zero_le n)
  rw [IsIso.eq_inv_comp, Over.w]

instance etale_zero : Etale (((SimplicialObject.cosk n).obj K).obj (op ⦋0⦌)).hom := by
  have := isIso_unit_app_left K n (Nat.zero_le n)
  rw [hom_zero]
  infer_instance

instance surjective_zero : Surjective (((SimplicialObject.cosk n).obj K).obj (op ⦋0⦌)).hom := by
  have := isIso_unit_app_left K n (Nat.zero_le n)
  rw [hom_zero]
  infer_instance

lemma isIso_matching_of_le {m : ℕ} (hm : n ≤ m) :
    IsIso (matchingHom ((SimplicialObject.cosk n).obj K) m) := by
  have h := (SimplicialObject.nonempty_truncCoskAdj_and_isIso_coskAdj_unit_app hm).2.1
    ((SimplicialObject.truncation n).obj K)
  have h' : IsIso ((SimplicialObject.coskAdj m).unit.app ((SimplicialObject.cosk n).obj K)) := h
  have : IsIso (((SimplicialObject.coskAdj m).unit.app ((SimplicialObject.cosk n).obj K)).app
      (op ⦋m + 1⦌)) := inferInstance
  exact inferInstanceAs (IsIso ((Over.forget X).map
    (((SimplicialObject.coskAdj m).unit.app ((SimplicialObject.cosk n).obj K)).app (op ⦋m + 1⦌))))

lemma matching_eq_of_lt {m : ℕ} (hm : m + 1 ≤ n) :
    haveI := isIso_unit_app_left K n hm
    matchingHom ((SimplicialObject.cosk n).obj K) m =
      inv ((unit K n).app (op ⦋m + 1⦌)).left ≫ matchingHom K m ≫
        (((SimplicialObject.cosk m).map (unit K n)).app (op ⦋m + 1⦌)).left := by
  have := isIso_unit_app_left K n hm
  rw [IsIso.eq_inv_comp, unit_matching]

lemma isIso_coskMap {m : ℕ} (hm : m + 1 ≤ n) :
    IsIso (((SimplicialObject.cosk m).map (unit K n)).app (op ⦋m + 1⦌)).left := by
  have := isIso_truncation_unit' K n (m := m) (by omega)
  have : IsIso ((SimplicialObject.cosk m).map (unit K n)) :=
    inferInstanceAs (IsIso ((SimplicialObject.Truncated.cosk m).map
      ((SimplicialObject.truncation m).map (unit K n))))
  exact inferInstanceAs (IsIso ((Over.forget X).map
    (((SimplicialObject.cosk m).map (unit K n)).app (op ⦋m + 1⦌))))

instance etale_matching (m : ℕ) : Etale (matchingHom ((SimplicialObject.cosk n).obj K) m) := by
  rcases Nat.lt_or_ge m n with hm | hm
  · have := isIso_unit_app_left K n hm
    have := isIso_coskMap K n hm
    rw [matching_eq_of_lt K n hm]
    infer_instance
  · have := isIso_matching_of_le K n hm
    infer_instance

instance surjective_matching (m : ℕ) :
    Surjective (matchingHom ((SimplicialObject.cosk n).obj K) m) := by
  rcases Nat.lt_or_ge m n with hm | hm
  · have := isIso_unit_app_left K n hm
    have := isIso_coskMap K n hm
    rw [matching_eq_of_lt K n hm]
    infer_instance
  · have := isIso_matching_of_le K n hm
    infer_instance

end CoskEtale

end StableAdams.EtaleHomotopyType
