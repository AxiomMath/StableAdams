module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.MatchingObject
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EtaleLocalHomeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic rows of rigid hypercoverings are hypercoverings by local sections

* `HasLocalSections g`: every point of the target has an open neighbourhood with a continuous section of `g`;
  `hasLocalSections_of_surjective_localHomeomorph`, and stability under precomposition with a map admitting a
  continuous right inverse and under postcomposition with a homeomorphism;
* `RigidCover.totalMap` is étale (Mathlib `IsZariskiLocalAtSource.sigmaDesc`), so its analytic point map is a local
  homeomorphism (`isLocalHomeomorph_Pt_map_of_etale`), and it is surjective on complex points (each point's
  chosen neighbourhood lifts it): `hasLocalSections_totalPt`;
* **`isHypercover_row`**: for a rigid hypercovering `R` of a complex scheme `X` (`Ω = ℂ`, `s : X ⟶ Spec ℂ`), the
  actual analytic row `rowY s R.W` with its actual augmentation `rowEps s R.W` satisfies `AnRow.IsHypercover`:
  local sections of `ε₀` (from `R.e₀`, `R.w₀`) and of the matching map `μY` in every degree `r + 1` (from `R.e r`,
  `R.w r`, the matching homeomorphism `matchPtHomeo` and its identification with the scheme matching map).

No finite-type, separatedness, Hausdorff or properness hypothesis is used; no global section is chosen.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology

namespace StableAdams.AlgebraicPermutativeCategories

namespace AnRow

/-! ### Local sections -/

/-- Local continuous sections at every point of the target. -/
def HasLocalSections {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (g : A → B) : Prop :=
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ σ : C(U, A), ∀ u, g (σ u) = u

theorem hasLocalSections_of_surjective_localHomeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} (hs : Function.Surjective g) (hl : IsLocalHomeomorph g) : HasLocalSections g := by
  intro b
  obtain ⟨a, rfl⟩ := hs b
  obtain ⟨e, ha, he⟩ := hl a
  refine ⟨e.target, e.open_target, ?_, ⟨fun u => e.symm u, e.continuousOn_symm.domRestrict⟩, fun u => ?_⟩
  · rw [he]; exact e.map_source ha
  · change g (e.symm u) = u
    rw [he]
    exact e.right_inv u.2

theorem HasLocalSections.comp_rightInv {A A' B : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] {g : A → B} (hg : HasLocalSections g) (h : A' → A) (k : C(A, A'))
    (hk : ∀ a, h (k a) = a) : HasLocalSections (g ∘ h) := by
  intro b
  obtain ⟨U, hU, hb, σ, hσ⟩ := hg b
  exact ⟨U, hU, hb, k.comp σ, fun u => by
    change g (h (k (σ u))) = u
    rw [hk, hσ]⟩

theorem HasLocalSections.homeo_comp {A B B' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace B'] {g : A → B} (hg : HasLocalSections g) (φ : B ≃ₜ B') : HasLocalSections (φ ∘ g) := by
  intro b'
  obtain ⟨U, hU, hb, σ, hσ⟩ := hg (φ.symm b')
  refine ⟨φ.symm ⁻¹' U, hU.preimage φ.symm.continuous, hb,
    σ.comp ⟨fun u => ⟨φ.symm u, u.2⟩, (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun u => ?_⟩
  change φ (g (σ ⟨φ.symm u, u.2⟩)) = u
  rw [hσ]
  exact φ.apply_symm_apply u

/-! ### Rigid covers on complex points -/

section cover

variable {Z : Scheme.{0}} (sZ : Z ⟶ SpecC) (A : RigidCover ℂ Z)

instance etale_totalMap : Etale A.totalMap := by
  have : IsZariskiLocalAtSource @Etale.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun x => (A.nbhd x).etale

/-- **Complex points of the total map of a rigid cover: a surjective local homeomorphism.** -/
theorem hasLocalSections_totalPt :
    HasLocalSections (Pt.map (A.totalMap ≫ sZ) A.totalMap rfl) := by
  refine hasLocalSections_of_surjective_localHomeomorph ?_
    (isLocalHomeomorph_Pt_map_of_etale (A.totalMap ≫ sZ) sZ A.totalMap rfl)
  intro x
  have hf : ((A.nbhd x.1).u ≫ Sigma.ι (fun y => (A.nbhd y).U) x.1) ≫ A.totalMap = x.1 := by
    rw [Category.assoc, RigidCover.ι_totalMap, (A.nbhd x.1).fac]
  refine ⟨⟨(A.nbhd x.1).u ≫ Sigma.ι (fun y => (A.nbhd y).U) x.1, ?_⟩, Subtype.ext hf⟩
  rw [← Category.assoc, hf, x.2]

/-- Transport along an identification `T ≅ total` compatible with the structure maps. -/
theorem hasLocalSections_of_total {T : Scheme.{0}} (e : T ≅ A.total) (t : T ⟶ Z) (ht : e.hom ≫ A.totalMap = t)
    (sT : T ⟶ SpecC) (hT : t ≫ sZ = sT) :
    HasLocalSections (Pt.map sT t hT) := by
  subst hT
  have h1 : e.hom ≫ A.totalMap ≫ sZ = t ≫ sZ := by rw [← Category.assoc, ht]
  have h2 : e.inv ≫ t ≫ sZ = A.totalMap ≫ sZ := by rw [← ht, ← Category.assoc, ← Category.assoc, e.inv_hom_id,
    Category.id_comp]
  have hc := (hasLocalSections_totalPt sZ A).comp_rightInv (Pt.map (t ≫ sZ) e.hom h1)
    ⟨Pt.map (A.totalMap ≫ sZ) e.inv h2, continuous_Pt_map _ _ _ _⟩
    (fun a => Subtype.ext (by
      change (a.1 ≫ e.inv) ≫ e.hom = a.1
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]))
  have heq : Pt.map (A.totalMap ≫ sZ) A.totalMap rfl ∘ Pt.map (t ≫ sZ) e.hom h1 = Pt.map (t ≫ sZ) t rfl := by
    funext y
    apply Subtype.ext
    change (y.1 ≫ e.hom) ≫ A.totalMap = y.1 ≫ t
    rw [Category.assoc, ht]
  rw [← heq]
  exact hc

end cover

/-! ### The analytic rows -/

open Simplicial

variable {X : Scheme.{0}} (s : X ⟶ SpecC) (R : StableAdams.EtaleHomotopyType.RigidHypercover ℂ X)

/-- **The analytic row of a rigid hypercovering of a complex scheme is a hypercovering by local sections.** -/
theorem isHypercover_row : IsHypercover (rowEps s R.W) where
  base t := by
    have h := hasLocalSections_of_total s R.A₀ R.e₀ (R.W.obj (op ⦋0⦌)).hom R.w₀ _ rfl t
    obtain ⟨U, hU, ht, σ, hσ⟩ := h
    exact ⟨U, hU, ht, σ, fun u => hσ u⟩
  step r w := by
    have h := hasLocalSections_of_total ((MO R.W r).hom ≫ s) (R.A r) (R.e r)
      (StableAdams.EtaleHomotopyType.matchingHom R.W r) (R.w r) _ (matchingHom_str s R.W r)
    have hμ := h.homeo_comp (matchPtHomeo s R.W r)
    have heq : (matchPtHomeo s R.W r) ∘ Pt.map _ (StableAdams.EtaleHomotopyType.matchingHom R.W r) (matchingHom_str s R.W r) =
        μY (rowEps s R.W) r := by
      funext y
      have := matchPtHomeo_matchingHom s R.W r y
      exact this
    rw [heq] at hμ
    exact hμ w

end AnRow

end StableAdams.AlgebraicPermutativeCategories
