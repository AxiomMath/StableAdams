module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.AffineProEtale
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.ArtinSplitting
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.Clopen
import StableAdams.AlgebraicGeometry.Limits.AffineProEtale
import StableAdams.AlgebraicGeometry.Morphisms.SeparatedCriterion
import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.ArtinSplitting
import StableAdams.AlgebraicGeometry.Morphisms.WidePullbackAffine
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hübner–Schmidt Prop. 7.14 from their Thm. 7.10

`HS710` is the étale case of Hübner–Schmidt, *The tame site of a scheme*, Thm. 7.10, stated over
an affine base scheme `Y` (`Y ≅ Spec A`). Affine pro-étale `Y`-schemes are the spectra of ind-étale
`A`-algebras, and their fibre product over `Y` is the spectrum of the tensor product:
*fibre products over an affine base of étale-acyclic affine pro-étale schemes are étale acyclic.*
That is the joins theorem (H–S Thm. 6.4/6.3, resting on Artin 1971, Thms. 2.2/2.5 and Prop. 3.2).

**`hs714_of_hs710 : HS710 → HS714`** proves the reduction (H–S Prop. 7.14(i), étale case) with
no further input. Their proof uses Prop. 7.13 (closed points vs. connected components). Here the
clopen neighbourhoods come instead from splitting Zariski covers (`exists_clopen_nbhd`):
1. `X` is separated and the fibre product `W` of the affine `Tᵢ` is affine
   (`isAffine_widePullback`);
2. for `w ∈ W`, the components `wᵢ ∈ Tᵢ` specialize to closed points `cᵢ`; an affine open `V ⊆ X`
   contains the images of the `cᵢ`, and each `cᵢ` has a clopen neighbourhood `Cᵢ ⊆ tᵢ⁻¹ V`. It
   contains `wᵢ`;
3. each `Cᵢ` is acyclic (`isEtaleAcyclic_restrict`) and affine pro-étale over `V`
   (`isAffineProEtale_restrict`). So `HS710` makes the wide pullback of the `Cᵢ` over `V` acyclic,
   and that wide pullback is the clopen piece `⋂ πᵢ⁻¹ Cᵢ ∋ w` of `W` (`piece_iso`);
4. `W` is quasi-compact and covered by acyclic clopens (`isEtaleAcyclic_of_clopen_cover`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

/-- **Hübner–Schmidt, Thm. 7.10, étale case**, over an affine base, as a statement. -/
def HS710 : Prop :=
  ∀ (Y : Scheme.{u}) [IsAffine Y] (n : ℕ) (T : Fin (n + 1) → Scheme.{u}) (t : ∀ i, T i ⟶ Y),
    (∀ i, IsAffineProEtale (t i)) → (∀ i, IsEtaleAcyclic (T i)) →
      IsEtaleAcyclic (widePullback Y T t)

section piece

variable {X : Scheme.{u}} {n : ℕ} {T : Fin (n + 1) → Scheme.{u}} {t : ∀ i, T i ⟶ X}
  (C : ∀ i, (T i).Opens) (V : X.Opens) (g : ∀ i, (C i).toScheme ⟶ V.toScheme)
  (hg : ∀ i, g i ≫ V.ι = (C i).ι ≫ t i)

/-- The clopen piece `⋂ πᵢ⁻¹ Cᵢ` of the wide pullback. -/
def piece : (widePullback X T t).Opens :=
  ⟨⋂ i, (WidePullback.π t i) ⁻¹' (C i : Set (T i)),
    isOpen_iInter_of_finite fun i => (C i).isOpen.preimage (WidePullback.π t i).continuous⟩

lemma mem_piece {w : (widePullback X T t : Scheme.{u})} :
    w ∈ piece C ↔ ∀ i, WidePullback.π t i w ∈ C i :=
  Set.mem_iInter

include hg in
lemma t_mem_V (i : Fin (n + 1)) (x : T i) (hx : x ∈ C i) : t i x ∈ V := by
  let x' : (C i).toScheme := ⟨x, hx⟩
  have h2 : V.ι (g i x') = t i x := by rw [← Scheme.Hom.comp_apply, hg]; rfl
  rw [← h2]; exact (g i x').2

/-- The lifts of the projections to the pieces. -/
def pieceπ (i : Fin (n + 1)) : (piece (t := t) C).toScheme ⟶ (C i).toScheme :=
  IsOpenImmersion.lift (C i).ι ((piece C).ι ≫ WidePullback.π t i) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact (mem_piece C).mp z.2 i)

lemma pieceπ_ι (i : Fin (n + 1)) :
    pieceπ C i ≫ (C i).ι = (piece (t := t) C).ι ≫ WidePullback.π t i :=
  IsOpenImmersion.lift_fac _ _ _

include hg in
/-- The lift of the base map to `V`. -/
def pieceBase : (piece (t := t) C).toScheme ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι ((piece C).ι ≫ WidePullback.base t) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply, ← WidePullback.π_arrow t 0, Scheme.Hom.comp_apply]
    exact t_mem_V C V g hg 0 _ ((mem_piece C).mp z.2 0))

lemma pieceBase_ι : pieceBase C V g hg ≫ V.ι = (piece (t := t) C).ι ≫ WidePullback.base t :=
  IsOpenImmersion.lift_fac _ _ _

/-- The map from the wide pullback over `V` to the wide pullback over `X`. -/
def toWP : widePullback V.toScheme (fun i => (C i).toScheme) g ⟶ widePullback X T t :=
  WidePullback.lift (WidePullback.base g ≫ V.ι) (fun i => WidePullback.π g i ≫ (C i).ι)
    (fun i => by rw [Category.assoc, ← hg, ← Category.assoc, WidePullback.π_arrow])

include hg in
/-- **The clopen piece is the wide pullback of the pieces over `V`.** -/
def piece_iso :
    (piece (t := t) C).toScheme ≅ widePullback V.toScheme (fun i => (C i).toScheme) g where
  hom := WidePullback.lift (pieceBase C V g hg) (pieceπ C) (fun i => by
    rw [← cancel_mono V.ι, Category.assoc, hg, ← Category.assoc, pieceπ_ι, Category.assoc,
      WidePullback.π_arrow, pieceBase_ι])
  inv := IsOpenImmersion.lift (piece C).ι (toWP C V g hg) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩
    refine (mem_piece C).mpr fun i => ?_
    rw [← Scheme.Hom.comp_apply, toWP, WidePullback.lift_π, Scheme.Hom.comp_apply]
    exact (WidePullback.π g i z).2)
  hom_inv_id := by
    rw [← cancel_mono (piece C).ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
    refine wp_hom_ext fun i => ?_
    rw [Category.assoc, toWP, WidePullback.lift_π, ← Category.assoc, WidePullback.lift_π,
      pieceπ_ι]
  inv_hom_id := by
    refine wp_hom_ext fun i => ?_
    rw [Category.assoc, WidePullback.lift_π, Category.id_comp, ← cancel_mono (C i).ι,
      Category.assoc, pieceπ_ι, ← Category.assoc, IsOpenImmersion.lift_fac, toWP,
      WidePullback.lift_π]

end piece

/-- **Hübner–Schmidt Prop. 7.14(i) (étale) follows from their Thm. 7.10 (étale).** -/
theorem hs714_of_hs710 (h : HS710.{u}) : HS714.{u} := by
  intro X hX n T t hTa hTp hTac
  classical
  haveI : X.IsSeparated := isSeparated_of_pairs fun x y => by
    obtain ⟨U, hU, hU'⟩ := hX {x, y}
    exact ⟨U, hU, hU' x (by simp), hU' y (by simp)⟩
  haveI := isAffine_widePullback n T t hTa
  refine isEtaleAcyclic_of_clopen_cover fun w => ?_
  have hcl : ∀ i, ∃ c : T i, (WidePullback.π t i w) ⤳ c ∧ IsClosed ({c} : Set (T i)) := fun i => by
    haveI := hTa i
    obtain ⟨c, hc, hcl⟩ := IsClosed.exists_closed_singleton (S := closure {WidePullback.π t i w})
      isClosed_closure ⟨_, subset_closure rfl⟩
    exact ⟨c, specializes_iff_mem_closure.mpr hc, hcl⟩
  choose c hsp hc using hcl
  obtain ⟨V, hV, hVc⟩ := hX (Finset.univ.image fun i => t i (c i))
  have hcV : ∀ i, c i ∈ t i ⁻¹ᵁ V := fun i =>
    hVc _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose Cs hCcl hcC hCV using fun i => exists_clopen_nbhd (hTac i) (t i ⁻¹ᵁ V) (hc i) (hcV i)
  let C : ∀ i, (T i).Opens := fun i => ⟨Cs i, (hCcl i).isOpen⟩
  have hwC : ∀ i, WidePullback.π t i w ∈ C i := fun i =>
    (hsp i).mem_open (hCcl i).isOpen (hcC i)
  let g : ∀ i, (C i).toScheme ⟶ V.toScheme := fun i =>
    IsOpenImmersion.lift V.ι ((C i).ι ≫ t i) (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact hCV i z.2)
  have hg : ∀ i, g i ≫ V.ι = (C i).ι ≫ t i := fun i => IsOpenImmersion.lift_fac _ _ _
  haveI : IsAffine V.toScheme := hV
  have hWPV := h V.toScheme n (fun i => (C i).toScheme) g
    (fun i => isAffineProEtale_restrict (hTp i) (C i) (hCcl i).isClosed hV (g i) (hg i))
    (fun i => isEtaleAcyclic_restrict (hTac i) (C i) (hCcl i).isClosed)
  refine ⟨piece C, ?_, (mem_piece C).mpr hwC, hWPV.of_iso (piece_iso C V g hg)⟩
  exact isClosed_iInter fun i => (hCcl i).isClosed.preimage (WidePullback.π t i).continuous

/-- **The displayed Artin splitting, conditional only on Hübner–Schmidt Thm. 7.10 (étale).** -/
theorem artinCechSplitting_of_finiteAffine_of_HS710 (h : HS710.{u}) {X : Scheme.{u}}
    [CompactSpace X] (hX : ∀ s : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U) :
    ArtinCechSplitting X :=
  artinCechSplitting_of_finiteAffine_of_HS714 (hs714_of_hs710 h) hX

end StableAdams.EtaleHomotopyType
