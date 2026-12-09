module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.BaseFiltration
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cell pullbacks of a simplicial map

For `p : X ⟶ Y` and an `a`-simplex `σ` of `Y` with characteristic map `σ̂ : Δ[a] ⟶ Y`, the
pullback `P_σ = σ̂^* X` is modelled concretely as the simplicial subset
`cellSub p σ ⊆ X × Δ[a]` of pairs `(x, t)` with `p x = σ̂ t`; `cellIsPullback` shows it is the
pullback. `P_{∂σ} = cellBd p σ` is the inverse image of `∂Δ[a]`.

* `cellπ p σ : P_σ ⟶ Δ[a]` is a Kan fibration when `p` is (`fibration_cellπ`);
* the fibre of `cellπ` over the vertex `0` is identified with `p⁻¹(σ(0))` (`cellFibreIso`), by
  the map `(x, t) ↦ x`;
* the simplices of `P_σ` outside `P_{∂σ}` are the `(x, t)` with `t` surjective; for such a
  simplex, `p x` has nondegenerate ancestor `σ` (when `σ` is nondegenerate), and `x` is
  nondegenerate if `(x, t)` is (`nonDegenerate_of_interior`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable {X Y : SSet.{u}} (p : X ⟶ Y)

/-- The characteristic map `σ̂ : Δ[a] ⟶ Y` of an `a`-simplex. -/
noncomputable abbrev charMap {a : ℕ} (σ : Y _⦋a⦌) : (Δ[a] : SSet.{u}) ⟶ Y := yonedaEquiv.symm σ

lemma charMap_app {a : ℕ} (σ : Y _⦋a⦌) {n : SimplexCategoryᵒᵖ} (t : (Δ[a] : SSet.{u}).obj n) :
    (charMap σ).app n t = Y.map (stdSimplex.objEquiv t).op σ := rfl

/-- `P_σ ⊆ X × Δ[a]`: the pairs `(x, t)` with `p x = σ̂ t`. -/
def cellSub {a : ℕ} (σ : Y _⦋a⦌) : (X ⊗ Δ[a]).Subcomplex where
  obj n := {z | p.app n z.1 = (charMap σ).app n z.2}
  map {n m} f := fun z hz => by
    change p.app m (X.map f z.1) = (charMap σ).app m ((Δ[a] : SSet.{u}).map f z.2)
    have h1 := ConcreteCategory.congr_hom (p.naturality f) z.1
    have h2 := ConcreteCategory.congr_hom ((charMap σ).naturality f) z.2
    simp only [ConcreteCategory.comp_apply] at h1 h2
    rw [h1, h2]
    exact congrArg (Y.map f) hz

variable {a : ℕ} (σ : Y _⦋a⦌)

/-- The cell pullback `P_σ`. -/
abbrev Cell : SSet.{u} := (cellSub p σ : SSet.{u})

/-- `P_σ ⟶ X`, `(x, t) ↦ x`. -/
noncomputable def cellX : Cell p σ ⟶ X := (cellSub p σ).ι ≫ fst _ _

/-- `P_σ ⟶ Δ[a]`, `(x, t) ↦ t`. -/
noncomputable def cellπ : Cell p σ ⟶ Δ[a] := (cellSub p σ).ι ≫ snd _ _

@[simp] lemma cellX_app {n : SimplexCategoryᵒᵖ} (z : (Cell p σ).obj n) :
    (cellX p σ).app n z = z.1.1 := rfl

@[simp] lemma cellπ_app {n : SimplexCategoryᵒᵖ} (z : (Cell p σ).obj n) :
    (cellπ p σ).app n z = z.1.2 := rfl

lemma cell_prop {n : SimplexCategoryᵒᵖ} (z : (Cell p σ).obj n) :
    p.app n z.1.1 = (charMap σ).app n z.1.2 := z.2

/-- Constructor for simplices of `P_σ`. -/
def cellMk {n : SimplexCategoryᵒᵖ} (x : X.obj n) (t : (Δ[a] : SSet.{u}).obj n)
    (h : p.app n x = (charMap σ).app n t) : (Cell p σ).obj n := ⟨(x, t), h⟩

@[reassoc]
lemma cell_w : cellX p σ ≫ p = cellπ p σ ≫ charMap σ := by
  ext n z
  exact z.2

/-- `P_σ` is the pullback of `p` along `σ̂`. -/
lemma cellIsPullback : IsPullback (cellX p σ) (cellπ p σ) p (charMap σ) := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext z; exact z.2
  · rintro z₁ z₂ ⟨h₁, h₂⟩
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro x t h
    exact ⟨cellMk p σ x t h, rfl, rfl⟩

/-- **The base change `P_σ ⟶ Δ[a]` of a Kan fibration is a Kan fibration.** -/
noncomputable instance fibration_cellπ [Fibration p] : Fibration (cellπ p σ) := by
  rw [modelCategoryQuillen.fibration_iff]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (cellIsPullback p σ)
    ((modelCategoryQuillen.fibration_iff p).1 inferInstance)

/-- `P_{∂σ} ⊆ P_σ`, the inverse image of `∂Δ[a]`. -/
noncomputable abbrev cellBd : (Cell p σ).Subcomplex := (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage (cellπ p σ)

lemma mem_cellBd_iff {n : ℕ} (z : (Cell p σ) _⦋n⦌) :
    z ∈ (cellBd p σ).obj (op ⦋n⦌) ↔ z.1.2 ∈ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) :=
  Iff.rfl

/-! ### The fibre over the initial vertex -/

/-- The initial vertex `σ(0) = σ̂(0)` of `σ`. -/
noncomputable abbrev vertex0 : Y _⦋0⦌ := (charMap σ).app _ (v0 a)

/-- The fibre of `P_σ ⟶ Δ[a]` over `0` maps to `p⁻¹(σ(0))` by `(x, t) ↦ x`. -/
noncomputable def cellFibreToFibre : (fib (cellπ p σ) : SSet.{u}) ⟶ (fibre p (vertex0 σ) : SSet.{u}) :=
  liftFibre (vertex0 σ) ((fib (cellπ p σ)).ι ≫ cellX p σ) (by
    rw [Category.assoc, cell_w, fibre_ι_comp_assoc, const_comp])

/-- `p⁻¹(σ(0)) ⟶ P_σ`, `x ↦ (x, 0)`. -/
noncomputable def fibreToCell : (fibre p (vertex0 σ) : SSet.{u}) ⟶ Cell p σ :=
  (cellIsPullback p σ).lift (fibre p (vertex0 σ)).ι (SSet.const (v0 a)) (by
    rw [fibre_ι_comp, const_comp])

@[reassoc (attr := simp)]
lemma fibreToCell_cellX : fibreToCell p σ ≫ cellX p σ = (fibre p (vertex0 σ)).ι :=
  (cellIsPullback p σ).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fibreToCell_cellπ : fibreToCell p σ ≫ cellπ p σ = SSet.const (v0 a) :=
  (cellIsPullback p σ).lift_snd _ _ _

/-- `p⁻¹(σ(0)) ⟶ F_σ`. -/
noncomputable def fibreToCellFibre : (fibre p (vertex0 σ) : SSet.{u}) ⟶ (fib (cellπ p σ) : SSet.{u}) :=
  liftFibre (v0 a) (fibreToCell p σ) (fibreToCell_cellπ p σ)

/-- **The fibre of `P_σ ⟶ Δ[a]` over `0` is `p⁻¹(σ(0))`**, by `(x, t) ↦ x`. -/
noncomputable def cellFibreIso : (fib (cellπ p σ) : SSet.{u}) ≅ (fibre p (vertex0 σ) : SSet.{u}) where
  hom := cellFibreToFibre p σ
  inv := fibreToCellFibre p σ
  hom_inv_id := by
    rw [← cancel_mono (fib (cellπ p σ)).ι]
    refine (cellIsPullback p σ).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, fibreToCellFibre, liftFibre_ι_assoc, fibreToCell_cellX,
        cellFibreToFibre, liftFibre_ι, Category.id_comp]
    · rw [Category.assoc, Category.assoc, fibreToCellFibre, liftFibre_ι_assoc, fibreToCell_cellπ,
        comp_const, Category.id_comp, fibre_ι_comp]
  inv_hom_id := by
    rw [← cancel_mono (fibre p (vertex0 σ)).ι, Category.assoc, cellFibreToFibre, liftFibre_ι,
      fibreToCellFibre, liftFibre_ι_assoc, fibreToCell_cellX, Category.id_comp]

@[reassoc (attr := simp)]
lemma cellFibreIso_hom_ι :
    (cellFibreIso p σ).hom ≫ (fibre p (vertex0 σ)).ι = (fib (cellπ p σ)).ι ≫ cellX p σ := rfl

/-! ### Simplices of `P_σ` and the ancestor of their image -/

lemma sset_naturality_apply {A B : SSet.{u}} (g : A ⟶ B) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (x : A.obj n) : g.app m (A.map f x) = B.map f (g.app n x) := by
  have h := ConcreteCategory.congr_hom (g.naturality f) x
  simp only [ConcreteCategory.comp_apply] at h
  exact h

lemma mem_skeleton_of_eq_map {n m k : ℕ} {y : Y _⦋n⦌} (f : ⦋n⦌ ⟶ ⦋m⦌) (w : Y _⦋m⦌)
    (hy : y = Y.map f.op w) (hm : m < k) : y ∈ (Y.skeleton k).obj (op ⦋n⦌) := by
  rw [hy]
  exact (Y.skeleton k).map f.op (Y.mem_skeleton w hm)

lemma hasAncestorLE_iff_mem_skeleton (b : ℕ) {n : ℕ} (x : X _⦋n⦌) :
    HasAncestorLE p ((b : ℤ) - 1) x ↔ p.app _ x ∈ (Y.skeleton b).obj (op ⦋n⦌) := by
  rw [← mem_baseSkeleton_iff]
  have : ((b : ℤ) - 1 + 1).toNat = b := by omega
  change p.app _ x ∈ (Y.skeleton _).obj _ ↔ _
  rw [this]

/-- Every simplex of `P_σ` lies over a simplex with ancestor dimension `≤ a`. -/
lemma hasAncestorLE_cell {n : ℕ} (z : (Cell p σ) _⦋n⦌) : HasAncestorLE p (a : ℤ) z.1.1 := by
  have h := (hasAncestorLE_iff_mem_skeleton p (a + 1) z.1.1).2
    (mem_skeleton_of_eq_map (stdSimplex.objEquiv z.1.2) σ (cell_prop p σ z) (by omega))
  push_cast at h
  simpa using h

/-- A simplex of `P_{∂σ}` lies over a simplex with ancestor dimension `< a`. -/
lemma hasAncestorLE_of_mem_cellBd {n : ℕ} (z : (Cell p σ) _⦋n⦌)
    (hz : z ∈ (cellBd p σ).obj (op ⦋n⦌)) : HasAncestorLE p ((a : ℤ) - 1) z.1.1 := by
  rw [hasAncestorLE_iff_mem_skeleton, cell_prop]
  obtain ⟨m, f, _, y, hy⟩ := (∂Δ[a] : SSet.{u}).exists_nonDegenerate ⟨z.1.2, hz⟩
  have hm : m < a := (∂Δ[a] : SSet.{u}).dim_lt_of_nonDegenerate y a
  have h2 : z.1.2 = (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).ι.app _
      ((∂Δ[a] : SSet.{u}).map f.op y.1) := by
    rw [← hy]; rfl
  refine mem_skeleton_of_eq_map f ((∂Δ[a].ι ≫ charMap σ).app _ y.1) ?_ hm
  rw [h2, NatTrans.comp_app, ConcreteCategory.comp_apply, ← sset_naturality_apply,
    ← sset_naturality_apply]

lemma epi_of_notMem_boundary {n : ℕ} (t : (Δ[a] : SSet.{u}) _⦋n⦌)
    (ht : t ∉ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋n⦌)) :
    Epi (stdSimplex.objEquiv t) := by
  rw [SimplexCategory.epi_iff_surjective]
  by_contra h
  exact ht h

lemma notMem_boundary_of_epi {n : ℕ} (f : ⦋n⦌ ⟶ ⦋a⦌) [hf : Epi f] :
    stdSimplex.objEquiv.symm f ∉ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) := by
  rw [SimplexCategory.epi_iff_surjective] at hf
  exact fun h => h hf

variable {σ}

/-- An interior simplex of `P_σ` lies over a simplex with ancestor exactly `σ`, of dimension `a`. -/
lemma not_hasAncestorLE_of_interior (hσ : σ ∈ Y.nonDegenerate a) {n : ℕ} (z : (Cell p σ) _⦋n⦌)
    (hz : z ∉ (cellBd p σ).obj (op ⦋n⦌)) : ¬ HasAncestorLE p ((a : ℤ) - 1) z.1.1 := by
  rintro ⟨m, f, hf, y, hm, hy⟩
  have := epi_of_notMem_boundary z.1.2 hz
  have h := Y.unique_nonDegenerate_dim (p.app _ z.1.1) f y hy (stdSimplex.objEquiv z.1.2) ⟨σ, hσ⟩
    (cell_prop p σ z)
  omega

/-- Interior simplices of different cells over the same simplex of `X` coincide. -/
lemma interior_unique {σ' : Y _⦋a⦌} (hσ : σ ∈ Y.nonDegenerate a) (hσ' : σ' ∈ Y.nonDegenerate a)
    {n : ℕ} (z : (Cell p σ) _⦋n⦌) (z' : (Cell p σ') _⦋n⦌)
    (hz : z ∉ (cellBd p σ).obj (op ⦋n⦌)) (hz' : z' ∉ (cellBd p σ').obj (op ⦋n⦌))
    (h : z.1.1 = z'.1.1) : σ = σ' ∧ z.1 = z'.1 := by
  have := epi_of_notMem_boundary z.1.2 hz
  have := epi_of_notMem_boundary z'.1.2 hz'
  have e1 : p.app _ z.1.1 = Y.map (stdSimplex.objEquiv z.1.2).op σ := cell_prop p σ z
  have e2 : p.app _ z.1.1 = Y.map (stdSimplex.objEquiv z'.1.2).op σ' := h ▸ cell_prop p σ' z'
  have hs := Y.unique_nonDegenerate_simplex (p.app _ z.1.1) (stdSimplex.objEquiv z.1.2)
    ⟨σ, hσ⟩ e1 (stdSimplex.objEquiv z'.1.2) ⟨σ', hσ'⟩ e2
  have hm := Y.unique_nonDegenerate_map (p.app _ z.1.1) (stdSimplex.objEquiv z.1.2)
    ⟨σ, hσ⟩ e1 (stdSimplex.objEquiv z'.1.2) ⟨σ', hσ'⟩ e2
  exact ⟨congrArg Subtype.val hs, Prod.ext h (stdSimplex.objEquiv.injective hm)⟩

/-- Every simplex of `X` over a simplex with ancestor of dimension exactly `a` comes from an
interior simplex of the cell of its ancestor. -/
lemma exists_interior {n : ℕ} (x : X _⦋n⦌) (h₁ : HasAncestorLE p (a : ℤ) x)
    (h₂ : ¬ HasAncestorLE p ((a : ℤ) - 1) x) :
    ∃ (τ : Y.nonDegenerate a) (z : (Cell p τ.1) _⦋n⦌),
      z ∉ (cellBd p τ.1).obj (op ⦋n⦌) ∧ z.1.1 = x := by
  obtain ⟨m, f, hf, y, hm, hy⟩ := h₁
  have hma : m = a := by
    by_contra hne
    exact h₂ ⟨m, f, hf, y, by omega, hy⟩
  subst hma
  exact ⟨y, cellMk p y.1 x (stdSimplex.objEquiv.symm f) hy, notMem_boundary_of_epi f, rfl⟩

/-- An interior nondegenerate simplex of `P_σ` lies over a nondegenerate simplex of `X`. -/
lemma nonDegenerate_of_interior (hσ : σ ∈ Y.nonDegenerate a) {n : ℕ} (z : (Cell p σ) _⦋n⦌)
    (hz : z ∉ (cellBd p σ).obj (op ⦋n⦌)) (hnd : z ∈ (Cell p σ).nonDegenerate n) :
    z.1.1 ∈ X.nonDegenerate n := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, mem_degenerate_iff]
  rintro ⟨m, hm, f, hf, x', hx'⟩
  obtain ⟨k, g, hg, w, hw⟩ := Y.exists_nonDegenerate (p.app _ x')
  have := epi_of_notMem_boundary z.1.2 hz
  have e1 : p.app _ z.1.1 = Y.map (stdSimplex.objEquiv z.1.2).op σ := cell_prop p σ z
  have e2 : p.app _ z.1.1 = Y.map (f ≫ g).op w.1 := by
    rw [← hx', sset_naturality_apply, hw, op_comp, Functor.map_comp_apply]
  have hk := Y.unique_nonDegenerate_dim (p.app _ z.1.1) (stdSimplex.objEquiv z.1.2) ⟨σ, hσ⟩ e1
    (f ≫ g) w e2
  subst hk
  have hs := Y.unique_nonDegenerate_simplex (p.app _ z.1.1) (stdSimplex.objEquiv z.1.2)
    ⟨σ, hσ⟩ e1 (f ≫ g) w e2
  have hmap := Y.unique_nonDegenerate_map (p.app _ z.1.1) (stdSimplex.objEquiv z.1.2)
    ⟨σ, hσ⟩ e1 (f ≫ g) w e2
  have hx'σ : p.app _ x' = (charMap σ).app _ (stdSimplex.objEquiv.symm g) := by
    rw [hw, ← hs]; rfl
  apply hnd
  refine ⟨m, hm, f, cellMk p σ x' (stdSimplex.objEquiv.symm g) hx'σ, ?_⟩
  refine Subtype.ext (Prod.ext hx' ?_)
  change stdSimplex.objEquiv.symm (f ≫ g) = z.1.2
  rw [← hmap]
  exact stdSimplex.objEquiv.symm_apply_apply _

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
