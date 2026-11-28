module

public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section

/-!
# The boundary of a simplex is a horn with one face glued on

For every `m : ℕ` the square of simplicial sets
```
∂Δ[m] ──δ₀──▶ Λ[m+1, 0]
  │              │
  ▼              ▼
Δ[m]  ──δ₀──▶ ∂Δ[m+1]
```
is a pushout (**`horn_face_isPushout`**): `∂Δ[m+1]` is the union of the horn `Λ[m+1, 0]` and the face
`δ₀ Δ[m]`, which meet in `δ₀ ∂Δ[m]`.
-/

open CategoryTheory Limits Simplicial SSet

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra.CellSquare

variable (m : ℕ)

/-- The face `δ₀ Δ[m]` of `Δ[m+1]`. -/
abbrev F0 : (Δ[m + 1] : SSet.{0}).Subcomplex := stdSimplex.face {(0 : Fin (m + 2))}ᶜ

/-- The horn `Λ[m+1, 0]`. -/
abbrev Hn : (Δ[m + 1] : SSet.{0}).Subcomplex := horn (m + 1) 0

/-- Their intersection. -/
abbrev A1 : (Δ[m + 1] : SSet.{0}).Subcomplex := F0 m ⊓ Hn m

theorem horn_le_boundary : Hn m ≤ boundary (m + 1) := by
  unfold Hn
  rw [horn_eq_iSup]
  exact iSup_le fun j => face_singleton_compl_le_boundary j.1

theorem sup_eq : F0 m ⊔ Hn m = boundary (m + 1) := by
  apply le_antisymm
  · exact sup_le (face_singleton_compl_le_boundary 0) (horn_le_boundary m)
  · rw [boundary_eq_iSup]
    refine iSup_le fun i => ?_
    by_cases h : i = 0
    · subst h; exact le_sup_left
    · exact (face_le_horn i 0 h).trans le_sup_right

theorem bicartSq : Subcomplex.BicartSq (A1 m) (F0 m) (Hn m) (boundary (m + 1)) :=
  { sup_eq := sup_eq m, inf_eq := rfl }

/-- The face map, as an order hom. -/
theorem δ0_asOrderHom {U : SimplexCategoryᵒᵖ} (y : (Δ[m] : SSet.{0}).obj U) (k : Fin (U.unop.len + 1)) :
    stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin (m + 2))).app U y) k = (stdSimplex.asOrderHom y k).succ :=
  rfl

theorem δ0_mem_F0 {U : SimplexCategoryᵒᵖ} (y : (Δ[m] : SSet.{0}).obj U) :
    (stdSimplex.δ (0 : Fin (m + 2))).app U y ∈ (F0 m).obj U := by
  change Finset.image _ ⊤ ≤ _
  intro a ha
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
  simp only [Finset.mem_compl, Finset.mem_singleton]
  exact Fin.succ_ne_zero (stdSimplex.asOrderHom y k)

theorem δ0_mem_Hn {U : SimplexCategoryᵒᵖ} (y : (Δ[m] : SSet.{0}).obj U) (hy : y ∈ (boundary m).obj U) :
    (stdSimplex.δ (0 : Fin (m + 2))).app U y ∈ (Hn m).obj U := by
  change Set.range _ ∪ {0} ≠ Set.univ
  change ¬Function.Surjective (stdSimplex.asOrderHom y) at hy
  intro h
  apply hy
  intro b
  have hb : b.succ ∈ Set.range (stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin (m + 2))).app U y)) ∪ {0} :=
    h ▸ Set.mem_univ _
  rcases hb with ⟨k, hk⟩ | hk
  · exact ⟨k, Fin.succ_injective _ (by rw [← hk]; rfl)⟩
  · exact absurd hk (Fin.succ_ne_zero b)

/-- The iso `Δ[m] ≅ δ₀ Δ[m]`. -/
abbrev psi : (Δ[m] : SSet.{0}) ≅ (F0 m : SSet.{0}) := stdSimplex.faceSingletonComplIso 0

theorem key : (Subcomplex.homOfLE (inf_le_left : A1 m ≤ F0 m) ≫ (psi m).inv) ≫ stdSimplex.δ 0 = (A1 m).ι := by
  rw [← stdSimplex.faceSingletonComplIso_hom_ι, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.homOfLE_ι]

theorem psi_inv_mem {U : SimplexCategoryᵒᵖ} (x : (A1 m : SSet.{0}).obj U) :
    (psi m).inv.app U ((Subcomplex.homOfLE inf_le_left).app U x) ∈ (boundary m).obj U := by
  set z := (psi m).inv.app U ((Subcomplex.homOfLE inf_le_left).app U x)
  have hz : (stdSimplex.δ (0 : Fin (m + 2))).app U z = x.1 := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (key m) U) x
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e
    exact e
  have hx : x.1 ∈ (Hn m).obj U := x.2.2
  rw [← hz] at hx
  change Set.range _ ∪ {0} ≠ Set.univ at hx
  change ¬Function.Surjective (stdSimplex.asOrderHom z)
  intro hs
  apply hx
  ext b
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨c, rfl⟩
  · exact Or.inr rfl
  · obtain ⟨k, hk⟩ := hs c
    exact Or.inl ⟨k, by rw [δ0_asOrderHom, hk]⟩

theorem range_le_A1 : Subcomplex.range (∂Δ[m].ι ≫ stdSimplex.δ (0 : Fin (m + 2))) ≤ A1 m := by
  intro U a ha
  obtain ⟨y, rfl⟩ := ha
  exact ⟨δ0_mem_F0 m y.1, δ0_mem_Hn m y.1 y.2⟩

theorem range_le_bdry : Subcomplex.range (Subcomplex.homOfLE (inf_le_left : A1 m ≤ F0 m) ≫ (psi m).inv) ≤
    boundary m := by
  intro U a ha
  obtain ⟨x, rfl⟩ := ha
  exact psi_inv_mem m x

/-- `∂Δ[m] ≅ δ₀ Δ[m] ∩ Λ[m+1, 0]`. -/
def phi : (∂Δ[m] : SSet.{0}) ≅ (A1 m : SSet.{0}) where
  hom := Subcomplex.lift (∂Δ[m].ι ≫ stdSimplex.δ 0) (range_le_A1 m)
  inv := Subcomplex.lift (Subcomplex.homOfLE inf_le_left ≫ (psi m).inv) (range_le_bdry m)
  hom_inv_id := by
    rw [← cancel_mono ∂Δ[m].ι, ← cancel_mono (stdSimplex.δ (0 : Fin (m + 2)))]
    simp only [Category.assoc, Subcomplex.lift_ι_assoc, Category.id_comp]
    have k := key m
    simp only [Category.assoc] at k
    rw [k, Subcomplex.lift_ι]
  inv_hom_id := by
    rw [← cancel_mono (A1 m).ι]
    simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    rw [← Category.assoc, Subcomplex.lift_ι, key]

theorem range_le_Hn : Subcomplex.range (∂Δ[m].ι ≫ stdSimplex.δ (0 : Fin (m + 2))) ≤ Hn m :=
  (range_le_A1 m).trans inf_le_right

/-- The restricted face map `∂Δ[m] ⟶ Λ[m+1, 0]`. -/
def faceToHorn : (∂Δ[m] : SSet.{0}) ⟶ (Λ[m + 1, 0] : SSet.{0}) :=
  Subcomplex.lift (∂Δ[m].ι ≫ stdSimplex.δ 0) (range_le_Hn m)

/-- The inclusion `Λ[m+1, 0] ⟶ ∂Δ[m+1]`. -/
abbrev hornToBdry : (Λ[m + 1, 0] : SSet.{0}) ⟶ (∂Δ[m + 1] : SSet.{0}) := Subcomplex.homOfLE (horn_le_boundary m)

theorem hornToBdry_ι : hornToBdry m ≫ ∂Δ[m + 1].ι = Λ[m + 1, 0].ι := Subcomplex.homOfLE_ι _

/-- **`∂Δ[m+1]` is the pushout of `Λ[m+1, 0] ⟵ ∂Δ[m] ⟶ Δ[m]`.** -/
theorem horn_face_isPushout :
    IsPushout (faceToHorn m) ∂Δ[m].ι (hornToBdry m) (boundary.ι (0 : Fin (m + 2))) := by
  refine (bicartSq m).isPushout.flip.of_iso (phi m).symm (Iso.refl _) (psi m).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono (Hn m).ι]
    simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, faceToHorn, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.homOfLE_ι]
    rw [← Category.assoc, show (phi m).inv ≫ ∂Δ[m].ι = Subcomplex.homOfLE inf_le_left ≫ (psi m).inv from
      Subcomplex.lift_ι _ (range_le_bdry m), key]
  · simp only [Iso.symm_hom]
    exact (Subcomplex.lift_ι _ (range_le_bdry m)).symm
  · simp
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [boundary.faceSingletonComplIso_inv_ι]
    rfl

end StableAdams.PLocalPicardGroup.InvertibleSpectra.CellSquare
