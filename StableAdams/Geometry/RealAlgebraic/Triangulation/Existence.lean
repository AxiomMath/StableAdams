module

public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.Existence
public import StableAdams.Geometry.RealAlgebraic.Triangulation.SimplicialComplex
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationCell
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationRange
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationContinuous
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationSurjective

@[expose] public section

/-!
# Triangulation of compact unions of cells

`triangulate`: for a cylindrical decomposition `𝒞` of `ℝⁿ` and a compact `K` that is a union of
cells of `𝒞`, there are a finite simplicial complex `L` and a continuous injective map `h` of its
realization onto `K` mapping every open simplex into a cell of `𝒞`.

The inductive step lifts a triangulation of the projection of `K` through the barycentric
subdivision (`BaseData.lift`, `BaseData.Psi`) and composes with the coordinate homeomorphism of
the decomposition.
-/

noncomputable section

open Set Finset

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- A triangulation of `K` compatible with the cells `𝒞`. -/
def Triangulates {n : ℕ} (𝒞 : Set (Set (Fin n → ℝ))) (K : Set (Fin n → ℝ)) : Prop :=
  ∃ (L : OSC) (h : (L.V → ℝ) → (Fin n → ℝ)), ContinuousOn h L.real ∧ InjOn h L.real ∧
    h '' L.real = K ∧ ∀ σ ∈ L.faces, ∃ C ∈ 𝒞, h '' L.openSimplex σ ⊆ C

/-- Every cylinder cell over a base cell meets every fibre over it. -/
lemma exists_mem_cyl {n : ℕ} {G : MvPolynomial (Fin (n + 1)) ℝ} {C : Set (Fin n → ℝ)} {r : ℕ}
    (hr : ∀ s ∈ C, secNum G s = r) {S : Set (Fin (n + 1) → ℝ)} (hS : S ∈ cylCells G C r)
    {s : Fin n → ℝ} (hs : s ∈ C) : ∃ z ∈ S, Fin.tail z = s := by
  rcases hS with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨Fin.cons (secVal G s j) s, ⟨by simpa using hs, by simp⟩, by simp⟩
  · -- a point of the band
    have hmem : ∀ c, (j = 0 ∨ secVal G s (j - 1) < c) → (j = r ∨ c < secVal G s j) →
        (Fin.cons c s : Fin (n + 1) → ℝ) ∈ bandCell G C r j := fun c h1 h2 =>
      ⟨by simpa using hs, by simpa using h1, by simpa using h2⟩
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      by_cases hr0 : r = 0
      · exact ⟨_, hmem 0 (Or.inl rfl) (Or.inl hr0.symm), by simp⟩
      · exact ⟨_, hmem (secVal G s 0 - 1) (Or.inl rfl) (Or.inr (by linarith)), by simp⟩
    · rcases eq_or_lt_of_le hj with hjr | hjr
      · exact ⟨_, hmem (secVal G s (j - 1) + 1) (Or.inr (by linarith)) (Or.inl hjr), by simp⟩
      · have hlt : secVal G s (j - 1) < secVal G s j :=
          secVal_strictMono _ _ (by omega) (by rw [hr s hs]; exact hjr)
        exact ⟨_, hmem ((secVal G s (j - 1) + secVal G s j) / 2) (Or.inr (by linarith))
          (Or.inr (by linarith)), by simp⟩

/-- The empty complex. -/
abbrev emptyOSC : OSC where
  V := Empty
  dec := inferInstance
  faces := ∅
  down := fun _ h => h.elim
  ne := fun _ h => h.elim

/-- The one-point complex. -/
abbrev pointOSC : OSC where
  V := Unit
  dec := inferInstance
  faces := {{()}}
  down := fun σ hσ τ hτ hne => by
    rw [Set.mem_singleton_iff] at hσ ⊢
    subst hσ
    obtain ⟨x, hx⟩ := hne
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨(Subsingleton.elim x ()) ▸ hx,
      fun y _ => Subsingleton.elim _ _⟩
  ne := fun σ hσ => by rw [Set.mem_singleton_iff.1 hσ]; exact Finset.singleton_nonempty _

/-- **Triangulation of compact unions of cells.** -/
theorem triangulate : ∀ (n : ℕ) (𝒞 : Set (Set (Fin n → ℝ))), IsCAD n 𝒞 → ⋃₀ 𝒞 = univ →
    ∀ (K : Set (Fin n → ℝ)), IsCompact K → (∀ C ∈ 𝒞, (C ∩ K).Nonempty → C ⊆ K) →
      Triangulates 𝒞 K
  | 0, 𝒞, h𝒞, _, K, _, hK => by
    have h𝒞' : 𝒞 = {Set.univ} := h𝒞
    have hE : ∀ t, t ∉ emptyOSC.real := fun t ht => by
      have := ht.2.1
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
    have hP : ∀ t ∈ pointOSC.real, t = fun _ => 1 := fun t ht => by
      have := ht.2.1
      rw [Fintype.sum_unique] at this
      funext v
      rw [Subsingleton.elim v default]; exact this
    by_cases hKe : K = ∅
    · refine ⟨emptyOSC, fun _ => 0, fun t ht => absurd ht (hE t), fun t ht => absurd ht (hE t),
        ?_, fun σ hσ => absurd hσ (Set.notMem_empty σ)⟩
      rw [hKe]
      ext t
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun u hu => absurd hu (hE u)
    · have hKu : K = Set.univ := by
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hKe
        exact eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      have hpt : (fun _ : pointOSC.V => (1 : ℝ)) ∈ pointOSC.real := by
        refine ⟨fun _ => zero_le_one, by rw [Fintype.sum_unique], ?_⟩
        have : pointOSC.supp (fun _ => (1 : ℝ)) = {()} := by
          ext v; simp [OSC.supp, Subsingleton.elim v ()]
        rw [this]; exact Set.mem_singleton _
      refine ⟨pointOSC, fun _ => 0, continuousOn_const, ?_, ?_, ?_⟩
      · intro t ht u hu _
        rw [hP t ht, hP u hu]
      · rw [hKu]
        exact eq_univ_of_forall fun y => ⟨_, hpt, Subsingleton.elim _ _⟩
      · intro σ _
        exact ⟨Set.univ, by rw [h𝒞']; exact Set.mem_singleton _, Set.subset_univ _⟩
  | n + 1, 𝒞, h𝒞, hcov, K, hKc, hK => by
    classical
    obtain ⟨Φ, 𝒞', G, r, hcad', -, hcov', hG, hSW, hcells, rfl⟩ := h𝒞
    -- pull back along the coordinate homeomorphism
    set Kt := Φ ⁻¹' K
    have hKtc : IsCompact Kt := by
      have : Kt = Φ.symm '' K := by
        ext z
        simp only [Kt, Set.mem_preimage, Set.mem_image]
        exact ⟨fun h => ⟨Φ z, h, by simp⟩, fun ⟨x, hx, hxz⟩ => by rw [← hxz]; simpa using hx⟩
      rw [this]; exact hKc.image Φ.symm.continuous
    have hcellK : ∀ C ∈ 𝒞', ∀ S ∈ cylCells G C (r C), (S ∩ Kt).Nonempty → S ⊆ Kt := by
      intro C hC S hS ⟨z, hzS, hzK⟩
      have := hK (Φ '' S) (mem_biUnion hC ⟨S, hS, rfl⟩) ⟨Φ z, ⟨z, hzS, rfl⟩, hzK⟩
      intro w hw; exact this ⟨w, hw, rfl⟩
    -- the projection is a compact union of base cells
    set K' := Fin.tail '' Kt
    have hK'c : IsCompact K' := hKtc.image (continuous_pi fun i => continuous_apply _)
    have hK'cells : ∀ C ∈ 𝒞', (C ∩ K').Nonempty → C ⊆ K' := by
      intro C hC ⟨s, hsC, z, hzK, hzs⟩
      obtain ⟨S, hS, hzS⟩ := mem_cyl_cover G C (r C) (hcells C hC).2.2 (hzs ▸ hsC)
      have hSK := hcellK C hC S hS ⟨z, hzS, hzK⟩
      intro s' hs'
      obtain ⟨z', hz'S, hz's⟩ := exists_mem_cyl (hcells C hC).2.2 hS hs'
      exact ⟨z', hSK hz'S, hz's⟩
    obtain ⟨L, g, hgc, hgi, hgimg, hgcomp⟩ := triangulate n 𝒞' hcad' hcov' K' hK'c hK'cells
    -- the base data
    choose! cellOf hcellOf hcellsub using hgcomp
    let B : BaseData L n :=
      { g := g
        gcont := hgc
        ginj := hgi
        G := G
        hG := hG
        hSW := hSW
        cell := cellOf
        delin := fun σ hσ => (hcells _ (hcellOf σ hσ)).2.1
        rr := fun σ => r (cellOf σ)
        num := fun σ hσ s hs => (hcells _ (hcellOf σ hσ)).2.2 s hs
        compat := fun σ hσ x hx => hcellsub σ hσ ⟨x, hx, rfl⟩ }
    have hKtcl : IsClosed Kt := hKtc.isClosed
    refine ⟨B.lift Kt, fun t => Φ (B.Psi t),
      Φ.continuous.comp_continuousOn BaseData.continuousOn_Psi, ?_, ?_, ?_⟩
    · intro t ht t' ht' he
      exact BaseData.Psi_injOn ht ht' (Φ.injective he)
    · ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact BaseData.Psi_mem hKtcl ht
      · intro hw
        have hz : Φ.symm w ∈ Kt := by simpa [Kt] using hw
        have htail : Fin.tail (Φ.symm w) ∈ B.g '' L.real := by
          show Fin.tail (Φ.symm w) ∈ g '' L.real
          rw [hgimg]; exact ⟨_, hz, rfl⟩
        obtain ⟨t, ht, hte⟩ := BaseData.Psi_surj htail hz
          (fun σ hσ S hS hne => hcellK _ (hcellOf σ hσ) S hS hne) hKtc.isBounded
        exact ⟨t, ht, by simp only; rw [hte, Homeomorph.apply_symm_apply]⟩
    · intro σ hσ
      obtain ⟨τ, hτ, S, hS, hsub⟩ := BaseData.Psi_openSimplex_cell (B := B) (K := Kt) hσ
      refine ⟨Φ '' S, mem_biUnion (hcellOf τ.1 hτ) ⟨S, hS, rfl⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨B.Psi t, hsub t ht, rfl⟩

end StableAdams.ConnectiveComplexKTheory.SingularLocal
