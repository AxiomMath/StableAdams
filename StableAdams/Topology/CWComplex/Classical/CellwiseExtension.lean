module

public import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import StableAdams.Topology.CWComplex.Classical.CellSystem

@[expose] public section

/-!
# Relative cell-by-cell extension over a parameter space

For a finite CW complex `C` with a subcomplex `A`, a compact Hausdorff parameter space `K` with a
closed "perimeter" `B ⊆ K`, a prior stage `H₀` on `A × K` and perimeter data `E` on `C × B`
agreeing on `A × B`, we extend to a map `H` on `C × K` restricting to `H₀` on `A × K` and to `E` on
`C × B` (`relCW_extend`), provided that for every relative cell of dimension `m` every map on
`(Sᵐ⁻¹ × K) ∪ (Dᵐ × B)` extends over `Dᵐ × K` (`CellExt m Y K B`).
-/

noncomputable section

open Metric Set Topology Topology.RelCWComplex

namespace StableAdams.SectionedFibrationClassification.Schubert

/-- **The cell-extension property in dimension `m`**: every map on
`(sphere × K) ∪ (closedBall × B)` extends continuously over `closedBall × K`. -/
def CellExt (m : ℕ) (Y K : Type*) [TopologicalSpace Y] [TopologicalSpace K] (B : Set K) : Prop :=
  ∀ f : (Fin m → ℝ) × K → Y,
    ContinuousOn f (sphere (0 : Fin m → ℝ) 1 ×ˢ univ ∪ closedBall (0 : Fin m → ℝ) 1 ×ˢ B) →
    ∃ g : (Fin m → ℝ) × K → Y, ContinuousOn g (closedBall (0 : Fin m → ℝ) 1 ×ˢ univ) ∧
      EqOn g f (sphere (0 : Fin m → ℝ) 1 ×ˢ univ ∪ closedBall (0 : Fin m → ℝ) 1 ×ˢ B)

/-- A function whose composite with a continuous map on a compact set is continuous is continuous
on the image (the image map is a closed map). -/
theorem continuousOn_of_comp_compact {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [T2Space β] {f : α → β} {S : Set α} (hS : IsCompact S)
    (hf : ContinuousOn f S) {g : β → γ} (hg : ContinuousOn (g ∘ f) S) : ContinuousOn g (f '' S) := by
  rw [continuousOn_iff_isClosed] at hg ⊢
  intro t ht
  obtain ⟨v, hv, hvt⟩ := hg t ht
  refine ⟨f '' (v ∩ S), ((hS.inter_left hv).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyt, x, hxS, rfl⟩
    have : x ∈ (g ∘ f) ⁻¹' t ∩ S := ⟨hyt, hxS⟩
    rw [hvt] at this
    exact ⟨⟨x, this, rfl⟩, x, hxS, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    have : x ∈ (g ∘ f) ⁻¹' t ∩ S := by rw [hvt]; exact hx
    exact ⟨this.1, x, hx.2, rfl⟩

variable {X K Y : Type*} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Y]

/-- **Extension over one cell.** -/
theorem extend_cell [T2Space X] [CompactSpace K] [T2Space K] {m : ℕ} {B : Set K} (hB : IsClosed B)
    {Z : Set X} (hZ : IsClosed Z) {φ : (Fin m → ℝ) → X} (hφ : ContinuousOn φ (closedBall 0 1))
    (hsph : MapsTo φ (sphere 0 1) Z) (hinj : InjOn φ (ball 0 1)) (hdis : Disjoint (φ '' ball 0 1) Z)
    {H E : X × K → Y} (hH : ContinuousOn H (Z ×ˢ univ))
    (hE : ContinuousOn E ((Z ∪ φ '' closedBall 0 1) ×ˢ B)) (hHE : EqOn H E (Z ×ˢ B))
    (hext : CellExt m Y K B) :
    ∃ H' : X × K → Y, ContinuousOn H' ((Z ∪ φ '' closedBall 0 1) ×ˢ univ) ∧
      EqOn H' H (Z ×ˢ univ) ∧ EqOn H' E ((Z ∪ φ '' closedBall 0 1) ×ˢ B) := by
  classical
  let F : (Fin m → ℝ) × K → X × K := fun q => (φ q.1, q.2)
  have hF : ContinuousOn F (closedBall (0 : Fin m → ℝ) 1 ×ˢ univ) :=
    (hφ.comp continuousOn_fst fun q hq => (mem_prod.1 hq).1).prodMk continuousOn_snd
  let f : (Fin m → ℝ) × K → Y := fun q =>
    if q.1 ∈ sphere (0 : Fin m → ℝ) 1 then H (F q) else E (F q)
  have hf : ContinuousOn f (sphere (0 : Fin m → ℝ) 1 ×ˢ univ ∪ closedBall (0 : Fin m → ℝ) 1 ×ˢ B) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_sphere.prod isClosed_univ)
      (isClosed_closedBall.prod hB)
    · refine (hH.comp (hF.mono (prod_mono sphere_subset_closedBall subset_rfl)) ?_).congr ?_
      · intro q hq; exact ⟨hsph hq.1, trivial⟩
      · intro q hq; simp only [f, hq.1, ↓reduceIte, Function.comp]
    · refine (hE.comp (hF.mono (prod_mono subset_rfl (subset_univ _))) ?_).congr ?_
      · intro q hq; exact ⟨Or.inr ⟨q.1, hq.1, rfl⟩, hq.2⟩
      · intro q hq
        by_cases hs : q.1 ∈ sphere (0 : Fin m → ℝ) 1
        · simp only [f, hs, ↓reduceIte, Function.comp]; exact hHE ⟨hsph hs, hq.2⟩
        · simp only [f, hs, ↓reduceIte, Function.comp]
  obtain ⟨g, hg, hgf⟩ := hext f hf
  let ψ := Function.invFunOn φ (ball (0 : Fin m → ℝ) 1)
  let H' : X × K → Y := fun p => if p.1 ∈ φ '' ball 0 1 then g (ψ p.1, p.2) else H p
  have hH'Z : EqOn H' H (Z ×ˢ univ) := fun p hp => by
    have : p.1 ∉ φ '' ball 0 1 := fun h => Set.disjoint_left.1 hdis h hp.1
    simp only [H', this, ↓reduceIte]
  have hcomp : EqOn (H' ∘ F) g (closedBall (0 : Fin m → ℝ) 1 ×ˢ univ) := by
    intro q hq
    by_cases hb : q.1 ∈ ball (0 : Fin m → ℝ) 1
    · have h1 : φ q.1 ∈ φ '' ball 0 1 := ⟨q.1, hb, rfl⟩
      have h2 : ψ (φ q.1) = q.1 := hinj.leftInvOn_invFunOn hb
      simp only [Function.comp, H', F, h1, ↓reduceIte, h2]
    · have hs : q.1 ∈ sphere (0 : Fin m → ℝ) 1 := CellSys.sphere_iff.2 ⟨hq.1, hb⟩
      have hz : φ q.1 ∈ Z := hsph hs
      have h1 : φ q.1 ∉ φ '' ball 0 1 := fun h => Set.disjoint_left.1 hdis h hz
      simp only [Function.comp, H', F, h1, ↓reduceIte]
      rw [hgf (Or.inl ⟨hs, trivial⟩)]
      simp only [f, hs, ↓reduceIte, F]
  have himg : F '' (closedBall (0 : Fin m → ℝ) 1 ×ˢ univ) = (φ '' closedBall 0 1) ×ˢ univ := by
    ext ⟨p, k⟩
    constructor
    · rintro ⟨⟨x, k'⟩, ⟨hx, -⟩, h⟩
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨x, hx, rfl⟩, trivial⟩
    · rintro ⟨⟨x, hx, rfl⟩, -⟩
      exact ⟨(x, k), ⟨hx, trivial⟩, rfl⟩
  have hcell : ContinuousOn H' ((φ '' closedBall 0 1) ×ˢ univ) := by
    rw [← himg]
    exact continuousOn_of_comp_compact ((isCompact_closedBall 0 1).prod isCompact_univ) hF
      (hg.congr hcomp)
  refine ⟨H', ?_, hH'Z, ?_⟩
  · rw [union_prod]
    exact ContinuousOn.union_of_isClosed (hH.congr hH'Z) hcell (hZ.prod isClosed_univ)
      ((((isCompact_closedBall 0 1).image_of_continuousOn hφ).isClosed).prod isClosed_univ)
  · rintro ⟨p, k⟩ ⟨hp, hk⟩
    by_cases h1 : p ∈ φ '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := h1
      have h3 := hcomp (show (x, k) ∈ closedBall (0 : Fin m → ℝ) 1 ×ˢ univ from
        ⟨ball_subset_closedBall hx, trivial⟩)
      simp only [Function.comp, F] at h3
      rw [h3, @hgf (x, k) (Or.inr ⟨ball_subset_closedBall hx, hk⟩)]
      have hs : x ∉ sphere (0 : Fin m → ℝ) 1 := fun hs => (CellSys.sphere_iff.1 hs).2 hx
      simp only [f, hs, ↓reduceIte, F]
    · have hz : p ∈ Z := by
        rcases hp with hp | ⟨x, hx, rfl⟩
        · exact hp
        · by_cases hb : x ∈ ball (0 : Fin m → ℝ) 1
          · exact absurd ⟨x, hb, rfl⟩ h1
          · exact hsph (CellSys.sphere_iff.2 ⟨hx, hb⟩)
      rw [hH'Z ⟨hz, trivial⟩]
      exact hHE ⟨hz, hk⟩

/-- **Relative extension over a finite CW pair.** Given a finite CW complex `C`, a subcomplex `A`,
a prior stage `H₀` continuous on `A × K`, perimeter data `E` continuous on `C × B` with
`H₀ = E` on `A × B`, and the extension property for every relative cell dimension, there is `H`
continuous on `C × K` with `H = H₀` on `A × K` and `H = E` on `C × B`. -/
theorem relCW_extend [T2Space X] [CompactSpace K] [T2Space K] {C : Set X} [CWComplex C]
    [RelCWComplex.Finite C] (A : Subcomplex C) {B : Set K} (hB : IsClosed B) {H₀ E : X × K → Y}
    (hH₀ : ContinuousOn H₀ ((A : Set X) ×ˢ univ)) (hE : ContinuousOn E (C ×ˢ B))
    (hH₀E : EqOn H₀ E ((A : Set X) ×ˢ B))
    (hext : ∀ m (j : cell C m), j ∉ A.I m → CellExt m Y K B) :
    ∃ H : X × K → Y, ContinuousOn H (C ×ˢ univ) ∧ EqOn H H₀ ((A : Set X) ×ˢ univ) ∧
      EqOn H E (C ×ˢ B) := by
  classical
  let Zs : ℕ → Set X := fun m => (A : Set X) ∪ (skeletonLT C (m : ℕ∞) : Set X)
  have hAC : (A : Set X) ⊆ C := RelCWComplex.Subcomplex.subset_complex A
  have hSC : ∀ m : ℕ, (skeletonLT C (m : ℕ∞) : Set X) ⊆ C := fun m =>
    RelCWComplex.Subcomplex.subset_complex _
  have hZC : ∀ m, Zs m ⊆ C := fun m => union_subset hAC (hSC m)
  have claim : ∀ m : ℕ, ∃ H : X × K → Y, ContinuousOn H (Zs m ×ˢ univ) ∧
      EqOn H H₀ ((A : Set X) ×ˢ univ) ∧ EqOn H E (Zs m ×ˢ B) := by
    intro m
    induction m with
    | zero =>
      have h0 : Zs 0 = A := by
        simp only [Zs, Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, union_empty]
      rw [h0]
      exact ⟨H₀, hH₀, fun _ _ => rfl, hH₀E⟩
    | succ m ih =>
      have : _root_.Finite (cell C m) := RelCWComplex.FiniteType.finite_cell (C := C) m
      have : Fintype (cell C m) := Fintype.ofFinite _
      have inner : ∀ F : Finset (cell C m), (∀ j ∈ F, j ∉ A.I m) →
          ∃ H : X × K → Y, ContinuousOn H ((Zs m ∪ ⋃ j ∈ F, closedCell m j) ×ˢ univ) ∧
            EqOn H H₀ ((A : Set X) ×ˢ univ) ∧ EqOn H E ((Zs m ∪ ⋃ j ∈ F, closedCell m j) ×ˢ B) := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          intro _
          simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] using ih
        | insert j F hjF ihF =>
          intro hF
          obtain ⟨H, hHc, hH0, hHE⟩ := ihF fun j' hj' => hF j' (Finset.mem_insert_of_mem hj')
          have hjA : j ∉ A.I m := hF j (Finset.mem_insert_self j F)
          set Z := Zs m ∪ ⋃ j' ∈ F, closedCell m j' with hZdef
          have hZcl : IsClosed Z :=
            (A.closed.union (skeletonLT C (m : ℕ∞)).closed).union
              (isClosed_biUnion_finset fun _ _ => isClosed_closedCell)
          have hZC' : Z ∪ closedCell m j ⊆ C :=
            union_subset (union_subset (hZC m) (iUnion₂_subset fun _ _ => closedCell_subset_complex _ _))
              (closedCell_subset_complex _ _)
          have hsph : MapsTo (map m j) (sphere 0 1) Z := fun x hx =>
            Or.inl (Or.inr (cellFrontier_subset_skeletonLT m j ⟨x, hx, rfl⟩))
          have hinj : InjOn (map m j) (ball 0 1) := by
            rw [← RelCWComplex.source_eq m j]; exact (map m j).injOn
          have hdis : Disjoint (map m j '' ball 0 1) Z := by
            change Disjoint (openCell m j) Z
            refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
            · exact RelCWComplex.Subcomplex.disjoint_openCell_subcomplex_of_not_mem A hjA
            · exact (disjoint_skeletonLT_openCell le_rfl).symm
            · refine Set.disjoint_iUnion₂_right.2 fun j' hj' => ?_
              have hne : j' ≠ j := fun h => hjF (h ▸ hj')
              rw [← cellFrontier_union_openCell_eq_closedCell]
              refine Disjoint.union_right ?_ ?_
              · exact (disjoint_skeletonLT_openCell le_rfl).symm.mono_right
                  (cellFrontier_subset_skeletonLT m j')
              · exact disjoint_openCell_of_ne (by
                  intro h; exact hne (eq_of_heq (Sigma.mk.inj h).2).symm)
          obtain ⟨H', h1, h2, h3⟩ := extend_cell hB hZcl (RelCWComplex.continuousOn m j) hsph hinj
            hdis hHc (hE.mono (prod_mono hZC' subset_rfl)) hHE (hext m j hjA)
          have hset : Z ∪ map m j '' closedBall 0 1 = Zs m ∪ ⋃ j' ∈ insert j F, closedCell m j' := by
            rw [Finset.set_biUnion_insert, hZdef]
            change _ ∪ closedCell m j = _
            ext x; simp only [mem_union]; tauto
          rw [hset] at h1 h3
          refine ⟨H', h1, fun p hp => (h2 ⟨Or.inl (Or.inl hp.1), trivial⟩).trans (hH0 hp), h3⟩
      obtain ⟨H, h1, h2, h3⟩ := inner (Finset.univ.filter fun j => j ∉ A.I m)
        (fun j hj => (Finset.mem_filter.1 hj).2)
      have hset : Zs m ∪ ⋃ j ∈ Finset.univ.filter (fun j => j ∉ A.I m), closedCell m j = Zs (m + 1) := by
        apply subset_antisymm
        · refine union_subset (union_subset subset_union_left ?_) ?_
          · have hmono : (skeletonLT C (m : ℕ∞) : Set X) ⊆ (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) :=
              SetLike.coe_subset_coe.mpr (skeletonLT_mono (C := C) (by exact_mod_cast Nat.le_succ m))
            exact subset_union_of_subset_right hmono _
          · refine iUnion₂_subset fun j _ => subset_union_of_subset_right ?_ _
            have := closedCell_subset_skeletonLT (C := C) m j
            simpa [Nat.cast_succ] using this
        · refine union_subset (subset_union_of_subset_left subset_union_left _) ?_
          have e := skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := C) m
          intro x hx
          have hx' : x ∈ (skeletonLT C (↑m + 1) : Set X) := by simpa [Nat.cast_succ] using hx
          rw [← e] at hx'
          rcases hx' with hx' | hx'
          · exact Or.inl (Or.inr hx')
          · obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
            by_cases hjA : j ∈ A.I m
            · exact Or.inl (Or.inl (RelCWComplex.Subcomplex.closedCell_subset_of_mem A hjA hj))
            · exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjA⟩, hj⟩)
      rw [hset] at h1 h3
      exact ⟨H, h1, h2, h3⟩
  -- the skeleta exhaust `C`
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := (∅ : Set X)))
  have hZM : Zs M = C := by
    refine subset_antisymm (hZC M) ?_
    intro x hx
    rw [← CWComplex.union (C := C)] at hx
    obtain ⟨m, j, hj⟩ : ∃ m, ∃ j : cell C m, x ∈ closedCell m j := by
      simpa only [mem_iUnion] using hx
    have hm : m < M := by
      by_contra h
      exact (hM m (not_lt.1 h)).false j
    refine Or.inr ?_
    have h1 := closedCell_subset_skeletonLT (C := C) m j hj
    have h2 : (skeletonLT C ((m : ℕ∞) + 1) : Set X) ⊆ (skeletonLT C (M : ℕ∞) : Set X) :=
      SetLike.coe_subset_coe.mpr (skeletonLT_mono (C := C) (by
        have : ((m + 1 : ℕ) : ℕ∞) ≤ (M : ℕ∞) := by exact_mod_cast hm
        simpa using this))
    exact h2 h1
  obtain ⟨H, h1, h2, h3⟩ := claim M
  rw [hZM] at h1 h3
  exact ⟨H, h1, h2, h3⟩

end StableAdams.SectionedFibrationClassification.Schubert
