module

public import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Self-maps of minimal fibrations

An endomorphism `f` of a minimal fibration `p : E ⟶ B`, over `B` and fibrewise homotopic to the
identity, is an isomorphism (`MinimalFibration.isIso_of_homotopy`; Goerss–Jardine, *Simplicial
Homotopy Theory*, Lemma I.10.4). Injectivity and surjectivity on `n`-simplices are proved by
induction on `n`, comparing fibrewise homotopies with `MinimalFibration.ι₀_eq` and `ι₁_eq`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open CartesianMonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

variable {E B : SSet.{u}} {p : E ⟶ B}


/-- Faces of a map out of `∂Δ[m + 1]` factoring through `f` give a factorization through the
range of `f`. -/
lemma range_le_of_faces {X Y : SSet.{u}} (f : X ⟶ Y) {m : ℕ} (g : (∂Δ[m + 1] : SSet.{u}) ⟶ Y)
    (h : ∀ i : Fin (m + 2), ∃ w : Δ[m] ⟶ X, boundary.ι i ≫ g = w ≫ f) :
    Subcomplex.range g ≤ Subcomplex.range f := by
  rintro d _ ⟨⟨x, hx⟩, rfl⟩
  simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
    Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff, op_unop] at hx
  obtain ⟨i, ⟨y, rfl⟩⟩ := hx
  obtain ⟨w, hw⟩ := h i
  refine ⟨w.app d (stdSimplex.objEquiv.symm y), ?_⟩
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hw d) (stdSimplex.objEquiv.symm y)
  exact this.symm.trans rfl

/-- A map `∂Δ[n] ⟶ Y` all of whose faces factor through a mono `f` factors through `f`. -/
lemma exists_boundary_factor {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] {n : ℕ} (z : Δ[n] ⟶ Y)
    (h : ∀ (m : ℕ) (_ : n = m + 1) (i : Fin (m + 2)) (z' : Δ[m + 1] ⟶ Y), HEq z' z →
      ∃ w : Δ[m] ⟶ X, stdSimplex.δ i ≫ z' = w ≫ f) :
    ∃ w : (∂Δ[n] : SSet.{u}) ⟶ X, w ≫ f = (∂Δ[n]).ι ≫ z := by
  have hle : Subcomplex.range ((∂Δ[n]).ι ≫ z) ≤ Subcomplex.range f := by
    cases n with
    | zero =>
      rintro d _ ⟨⟨x, hx⟩, rfl⟩
      rw [boundary_zero] at hx
      exact hx.elim
    | succ m =>
      refine range_le_of_faces f _ fun i => ?_
      obtain ⟨w, hw⟩ := h m rfl i z HEq.rfl
      exact ⟨w, by rw [← boundary.ι_ι_assoc] at hw; exact hw⟩
  exact ⟨Subcomplex.lift _ hle ≫ inv (Subcomplex.toRange f), by
    rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι f).symm, Subcomplex.lift_ι]⟩

namespace MinimalFibration

variable [hp : MinimalFibration p] (f : E ⟶ E) (hf : f ≫ p = p) (H : E ⊗ Δ[1] ⟶ E)
  (hH₀ : ι₀ ≫ H = 𝟙 _) (hH₁ : ι₁ ≫ H = f) (hHp : H ≫ p = fst _ _ ≫ p)

include hf hH₀ hH₁ hHp

lemma eq_of_comp_eq_of_homotopy {n : ℕ} (x y : Δ[n] ⟶ E) (hxy : x ≫ f = y ≫ f)
    (hbd : (∂Δ[n]).ι ≫ x = (∂Δ[n]).ι ≫ y) : x = y := by
  have hpy : y ≫ p = x ≫ p := by rw [← hf, reassoc_of% hxy]
  have := hp.ι₀_eq (x ▷ Δ[1] ≫ H) (y ▷ Δ[1] ≫ H) (x ≫ p)
    (by rw [Category.assoc, hHp, whiskerRight_fst_assoc])
    (by rw [Category.assoc, hHp, whiskerRight_fst_assoc, hpy])
    (by rw [← comp_whiskerRight_assoc, hbd, comp_whiskerRight_assoc])
    (by rw [ι₁_comp_assoc, ι₁_comp_assoc, hH₁, hxy])
  rwa [ι₀_comp_assoc, ι₀_comp_assoc, hH₀, Category.comp_id, Category.comp_id] at this

lemma injective_of_homotopy (n : ℕ) :
    ∀ x y : Δ[n] ⟶ E, x ≫ f = y ≫ f → x = y := by
  induction n with
  | zero =>
    exact fun x y hxy => eq_of_comp_eq_of_homotopy f hf H hH₀ hH₁ hHp x y hxy boundary.hom_ext₀
  | succ m ih =>
    refine fun x y hxy => eq_of_comp_eq_of_homotopy f hf H hH₀ hH₁ hHp x y hxy
      (boundary.hom_ext fun i => ?_)
    rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc]
    exact ih _ _ (by rw [Category.assoc, Category.assoc, hxy])

lemma mono_of_homotopy : Mono f := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ n => ?_
  rw [mono_iff_injective]
  intro a b hab
  apply yonedaEquiv.symm.injective
  apply injective_of_homotopy f hf H hH₀ hH₁ hHp n
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hab

lemma exists_preimage_of_boundary {n : ℕ} (z : Δ[n] ⟶ E) (w : (∂Δ[n] : SSet.{u}) ⟶ E)
    (hw : w ≫ f = (∂Δ[n]).ι ≫ z) : ∃ y : Δ[n] ⟶ E, y ≫ f = z := by
  have := hp.fibration
  have hwp : w ≫ p = (∂Δ[n]).ι ≫ z ≫ p := by rw [← hf, reassoc_of% hw, hf]
  obtain ⟨ψ, hψ₁, hψ, hψp⟩ := homotopy_extension₁ (A := ∂Δ[n]) p (w ▷ Δ[1] ≫ H) z
    (by rw [ι₁_comp_assoc, hH₁, hw]) (fst _ _ ≫ z ≫ p) (by rw [ι₁_fst_assoc])
    (by rw [whiskerRight_fst_assoc, Category.assoc, hHp, whiskerRight_fst_assoc, hwp])
  have hyp : (ι₀ ≫ ψ) ≫ p = z ≫ p := by rw [Category.assoc, hψp, ι₀_fst_assoc]
  have hyb : (∂Δ[n]).ι ≫ ι₀ ≫ ψ = w := by
    rw [← ι₀_comp_assoc, hψ, ι₀_comp_assoc, hH₀, Category.comp_id]
  refine ⟨ι₀ ≫ ψ, ?_⟩
  have := hp.ι₁_eq ((ι₀ ≫ ψ) ▷ Δ[1] ≫ H) ψ (z ≫ p)
    (by rw [Category.assoc, hHp, whiskerRight_fst_assoc, hyp]) hψp
    (by rw [← comp_whiskerRight_assoc, hyb, hψ])
    (by rw [ι₀_comp_assoc, hH₀, Category.comp_id])
  rwa [ι₁_comp_assoc, hH₁, hψ₁] at this

lemma surjective_of_homotopy (n : ℕ) : ∀ z : Δ[n] ⟶ E, ∃ y : Δ[n] ⟶ E, y ≫ f = z := by
  have := mono_of_homotopy f hf H hH₀ hH₁ hHp
  induction n with
  | zero =>
    intro z
    obtain ⟨w, hw⟩ := exists_boundary_factor f z (fun m hm => by omega)
    exact exists_preimage_of_boundary f hf H hH₀ hH₁ hHp z w hw
  | succ m ih =>
    intro z
    obtain ⟨w, hw⟩ := exists_boundary_factor f z (fun m' hm i z' hz' => by
      obtain rfl : m = m' := by omega
      obtain rfl := eq_of_heq hz'
      obtain ⟨w, hw⟩ := ih (stdSimplex.δ i ≫ z')
      exact ⟨w, hw.symm⟩)
    exact exists_preimage_of_boundary f hf H hH₀ hH₁ hHp z w hw

lemma epi_of_homotopy : Epi f := by
  rw [NatTrans.epi_iff_epi_app]
  intro d
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ n => ?_
  rw [epi_iff_surjective]
  intro b
  obtain ⟨y, hy⟩ := surjective_of_homotopy f hf H hH₀ hH₁ hHp n (yonedaEquiv.symm b)
  refine ⟨yonedaEquiv y, ?_⟩
  rw [← yonedaEquiv_comp, hy, Equiv.apply_symm_apply]

/-- **Goerss–Jardine, Lemma I.10.4.** An endomorphism of a minimal fibration over the base which
is fibrewise homotopic to the identity is an isomorphism. -/
theorem isIso_of_homotopy : IsIso f := by
  have := mono_of_homotopy f hf H hH₀ hH₁ hHp
  have := epi_of_homotopy f hf H hH₀ hH₁ hHp
  exact isIso_of_mono_of_epi f

end MinimalFibration

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
