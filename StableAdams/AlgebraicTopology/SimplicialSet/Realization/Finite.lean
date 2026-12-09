module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.ChainCoupling
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Topology.CWComplex.Classical.CompactHausdorffPushout
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite simplicial realizations are compact Hausdorff

* `compactSpace_of_finite`: `|K|` is compact when `K` has finitely many nondegenerate
  simplices (every point lies in the image of a nondegenerate characteristic map);
* `injective_toTop_map_ι`: for a subcomplex `A ⊆ Δ[d]`, the realized inclusion
  `|A| → |Δ[d]|` is injective (every point of `|A|` has a canonical representative given by
  the support of its barycentric coordinates in `Δᵈ`);
* `t2Space_of_finite`: `|K|` is Hausdorff for finite `K`, by induction over Mathlib's skeletal
  pushouts `∂Δ[d] ⊔ … → Δ[d] ⊔ …` and the closed attachment lemma.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace FiniteRealization

open RealizationPiZero ChainCoupling

/-! ### Compactness -/

theorem compactSpace_of_finite (K : SSet.{u}) [K.Finite] : CompactSpace |K| := by
  have hcov : (Set.univ : Set |K|) = ⋃ x : K.N, Set.range (simplex x.simplex) := by
    refine (Set.eq_univ_of_forall fun z => ?_).symm
    obtain ⟨n, s, t, rfl⟩ := exists_simplex z
    obtain ⟨m, f, _, y, rfl⟩ := K.exists_nonDegenerate s
    refine Set.mem_iUnion.2 ⟨SSet.N.mk _ y.2, ⟨stdSimplex.map f.toOrderHom t, ?_⟩⟩
    exact (simplex_map f y.1 t).symm
  refine ⟨?_⟩
  rw [hcov]
  exact isCompact_iUnion fun x => isCompact_range (simplex x.simplex).continuous

/-! ### Subcomplexes of a standard simplex -/

section Sub

variable {d : ℕ} (A : (Δ[d] : SSet.{u}).Subcomplex)

/-- The barycentric image of a simplex of `A`. -/
noncomputable def bary {n : ℕ} (s : (A : SSet.{u}) _⦋n⦌) (w : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex ℝ (Fin (d + 1)) :=
  stdSimplex.map (SSet.stdSimplex.objEquiv s.1).toOrderHom w

/-- The support simplex of a point of `Δᵈ`. -/
noncomputable def supp (μ : stdSimplex ℝ (Fin (d + 1))) : (Δ[d] : SSet.{u}) _⦋gDim μ⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (gEnum μ).toOrderHom)

lemma canon_congr {μ μ' : stdSimplex ℝ (Fin (d + 1))} (hμ : μ = μ')
    (h : supp.{u} μ ∈ A.obj _) : ∃ h' : supp.{u} μ' ∈ A.obj _,
      simplex (K := (A : SSet.{u})) ⟨supp μ, h⟩ (gWeights μ) =
        simplex (K := (A : SSet.{u})) ⟨supp μ', h'⟩ (gWeights μ') := by
  subst hμ
  exact ⟨h, rfl⟩

lemma canon_pos {m : ℕ} (s : (A : SSet.{u}) _⦋m⦌) (w : stdSimplex ℝ (Fin (m + 1)))
    (hw : ∀ i, 0 < w i) : ∃ h : supp.{u} (bary A s w) ∈ A.obj _,
      simplex s w = simplex (K := (A : SSet.{u})) ⟨supp (bary A s w), h⟩
        (gWeights (bary A s w)) := by
  set τ := SSet.stdSimplex.objEquiv s.1 with hτdef
  set μ := bary A s w with hμ
  have hpos : ∀ i, 0 < μ (τ i) := fun i => lt_of_lt_of_le (hw i) (le_map_apply _ w i)
  choose π hπ using fun i => exists_gEnum_eq μ (hpos i)
  have hmono : Monotone π := by
    intro i i' hii'
    have : gEnum μ (π i) ≤ gEnum μ (π i') := by
      rw [hπ, hπ]
      exact τ.toOrderHom.monotone hii'
    exact (gEnum μ).le_iff_le.1 this
  let πH : ⦋m⦌ ⟶ ⦋gDim μ⦌ := SimplexCategory.Hom.mk ⟨π, hmono⟩
  let γH : ⦋gDim μ⦌ ⟶ ⦋d⦌ := SimplexCategory.Hom.mk (gEnum μ).toOrderHom
  have hfac : πH ≫ γH = τ := by
    ext i : 3
    exact hπ i
  have hsurj : Function.Surjective π := by
    intro j
    by_contra hne
    push Not at hne
    have h0 : μ (gEnum μ j) = 0 := by
      apply map_apply_eq_zero
      intro i hi
      exact hne i ((gEnum μ).injective ((hπ i).trans hi))
    exact absurd (gEnum_pos μ j) (by rw [h0]; exact lt_irrefl 0)
  have : Epi πH := by
    rw [SimplexCategory.epi_iff_surjective]
    exact hsurj
  have : IsSplitEpi πH := isSplitEpi_of_epi πH
  have hsec : section_ πH ≫ τ = γH := by
    rw [← hfac, ← Category.assoc, IsSplitEpi.id, Category.id_comp]
  have heq : supp.{u} μ = (Δ[d] : SSet.{u}).map (section_ πH).op s.1 := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [supp, Equiv.apply_symm_apply]
    exact hsec.symm
  have hmem : supp.{u} μ ∈ A.obj _ := heq ▸ A.map (section_ πH).op s.2
  refine ⟨hmem, ?_⟩
  have hs : s = (A : SSet.{u}).map πH.op ⟨supp μ, hmem⟩ := by
    apply Subtype.ext
    change s.1 = SSet.stdSimplex.objEquiv.symm (πH ≫ γH)
    rw [hfac, hτdef, Equiv.symm_apply_apply]
  have hwt : stdSimplex.map πH.toOrderHom w = gWeights μ := by
    apply map_injective (gEnum μ).injective
    rw [map_gEnum_gWeights, stdSimplex.map_comp_apply]
    change _ = stdSimplex.map τ.toOrderHom w
    rw [← hfac]
    rfl
  rw [hs]
  exact (simplex_map (K := (A : SSet.{u})) πH _ w).trans (congrArg _ hwt)

lemma canon (n : ℕ) (s : (A : SSet.{u}) _⦋n⦌) (w : stdSimplex ℝ (Fin (n + 1))) :
    ∃ h : supp.{u} (bary A s w) ∈ A.obj _,
      simplex s w = simplex (K := (A : SSet.{u})) ⟨supp (bary A s w), h⟩
        (gWeights (bary A s w)) := by
  let e : ⦋gDim w⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (gEnum w).toOrderHom
  have h1 : simplex s w = simplex ((A : SSet.{u}).map e.op s) (gWeights w) := by
    rw [simplex_map]
    exact congrArg _ (map_gEnum_gWeights w).symm
  have h2 : bary A ((A : SSet.{u}).map e.op s) (gWeights w) = bary A s w := by
    unfold bary
    refine Eq.trans ?_ (congrArg _ (map_gEnum_gWeights w))
    rw [stdSimplex.map_comp_apply]
    rfl
  obtain ⟨hm, he⟩ := canon_pos A ((A : SSet.{u}).map e.op s) (gWeights w) (gEnum_pos w)
  obtain ⟨hm', he'⟩ := canon_congr A h2 hm
  exact ⟨hm', h1.trans (he.trans he')⟩

lemma toTop_ι_simplex {n : ℕ} (s : (A : SSet.{u}) _⦋n⦌) (w : stdSimplex ℝ (Fin (n + 1))) :
    SSet.toTop.map A.ι (simplex s w) = stdSimplexHomeo d (bary A s w) := by
  rw [simplex_naturality, simplex_stdSimplex]
  rfl

/-- The realized inclusion of a subcomplex of `Δ[d]` is injective. -/
theorem injective_toTop_map_ι : Function.Injective (SSet.toTop.map A.ι) := by
  intro z z' hzz
  obtain ⟨n, s, w, rfl⟩ := exists_simplex z
  obtain ⟨n', s', w', rfl⟩ := exists_simplex z'
  rw [toTop_ι_simplex, toTop_ι_simplex] at hzz
  have hb := (stdSimplexHomeo d).injective hzz
  obtain ⟨h1, e1⟩ := canon A n s w
  obtain ⟨h2, e2⟩ := canon A n' s' w'
  obtain ⟨h3, e3⟩ := canon_congr A hb h1
  rw [e1, e2, e3]

end Sub

/-! ### Discrete colimits in `TopCat` -/

section Discrete

variable {J : Type u} (G : Discrete J ⥤ TopCat.{u})

/-- The topological sum. -/
abbrev SigmaSp : Type u := Σ j : J, G.obj ⟨j⟩

/-- The cocone on the topological sum. -/
def sigmaCocone : Cocone G where
  pt := TopCat.of (SigmaSp G)
  ι := Discrete.natTrans fun j => TopCat.ofHom
    ⟨fun y => (⟨j.as, y⟩ : SigmaSp G),
      continuous_sigmaMk (σ := fun j : J => (G.obj ⟨j⟩ : Type u)) (i := j.as)⟩

variable {G} {c : Cocone G}

lemma jointly_surjective (hc : IsColimit c) (x : c.pt) : ∃ j y, c.ι.app j y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget TopCat.{u}) hc) x

lemma desc_sigma_apply (hc : IsColimit c) (j : Discrete J) (y : G.obj j) :
    (hc.desc (sigmaCocone G) (c.ι.app j y) : SigmaSp G) = ⟨j.as, y⟩ :=
  ConcreteCategory.congr_hom (hc.fac (sigmaCocone G) j) y

lemma injective_desc_sigma (hc : IsColimit c) : Function.Injective (hc.desc (sigmaCocone G)) := by
  intro x x' h
  obtain ⟨j, y, rfl⟩ := jointly_surjective hc x
  obtain ⟨j', y', rfl⟩ := jointly_surjective hc x'
  rw [desc_sigma_apply hc, desc_sigma_apply hc] at h
  obtain ⟨j⟩ := j
  obtain ⟨j'⟩ := j'
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq h2
  rfl

lemma t2Space_of_isColimit (hc : IsColimit c) (h : ∀ j, T2Space (G.obj j)) : T2Space c.pt := by
  have : ∀ j : J, T2Space (G.obj ⟨j⟩) := fun j => h ⟨j⟩
  have : T2Space (SigmaSp G) := inferInstance
  exact T2Space.of_injective_continuous (Y := SigmaSp G) (injective_desc_sigma hc)
    (hc.desc (sigmaCocone G)).hom.continuous

/-- A map between discrete colimits that is injective on each summand and preserves summands is
injective. -/
lemma injective_of_isColimit (hc : IsColimit c) {G' : Discrete J ⥤ TopCat.{u}} {c' : Cocone G'} (hc' : IsColimit c')
    (f : c.pt ⟶ c'.pt) (g : ∀ j, G.obj j → G'.obj j) (hg : ∀ j, Function.Injective (g j))
    (hf : ∀ j y, f (c.ι.app j y) = c'.ι.app j (g j y)) : Function.Injective f := by
  intro x x' h
  obtain ⟨j, y, rfl⟩ := jointly_surjective hc x
  obtain ⟨j', y', rfl⟩ := jointly_surjective hc x'
  have h' := congrArg (hc'.desc (sigmaCocone G')) h
  rw [hf, hf, desc_sigma_apply hc', desc_sigma_apply hc'] at h'
  obtain ⟨j⟩ := j
  obtain ⟨j'⟩ := j'
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h'
  rw [hg _ (eq_of_heq h2)]

end Discrete

/-! ### Skeletal induction -/

instance t2Space_stdSimplex (d : ℕ) : T2Space |(Δ[d] : SSet.{u})| :=
  (stdSimplexHomeo d).symm.isEmbedding.t2Space

section Skeleton

open SSet SSet.relativeCellComplexOfMono

variable (K : SSet.{u}) [K.Finite]

instance finite_cell (d : ℕ) : Finite (Cell (⊥ : K.Subcomplex).ι d) :=
  Finite.of_injective (fun c => (⟨c.simplex, c.nonDegenerate⟩ : K.nonDegenerate d))
    (fun _ _ h => Cell.ext (congrArg Subtype.val h))

omit [K.Finite] in
lemma t2Space_sigmaStdSimplex (d : ℕ) :
    T2Space |sigmaStdSimplex (⊥ : K.Subcomplex).ι d| :=
  t2Space_of_isColimit (isColimitOfPreserves SSet.toTop
    (colimit.isColimit (Discrete.functor fun _ : Cell (⊥ : K.Subcomplex).ι d => (Δ[d] : SSet.{u}))))
    (fun _ => inferInstanceAs (T2Space |(Δ[d] : SSet.{u})|))

omit [K.Finite] in
lemma injective_toTop_l (d : ℕ) : Function.Injective (SSet.toTop.map (l (⊥ : K.Subcomplex).ι d)) :=
  injective_of_isColimit (isColimitOfPreserves SSet.toTop
      (colimit.isColimit (Discrete.functor fun _ : Cell (⊥ : K.Subcomplex).ι d =>
        (∂Δ[d] : SSet.{u}))))
    (isColimitOfPreserves SSet.toTop
      (colimit.isColimit (Discrete.functor fun _ : Cell (⊥ : K.Subcomplex).ι d =>
        (Δ[d] : SSet.{u}))))
    _ (fun _ => SSet.toTop.map (∂Δ[d]).ι) (fun _ => injective_toTop_map_ι _)
    (fun ⟨c⟩ y => by
      have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map (Cell.ι_l c)) y
      simp only [Functor.map_comp] at this
      exact this)

lemma compact_t2_skeleton (n : ℕ) :
    CompactSpace |(skeletonOfMono (⊥ : K.Subcomplex).ι n : SSet.{u})| ∧
      T2Space |(skeletonOfMono (⊥ : K.Subcomplex).ι n : SSet.{u})| := by
  induction n with
  | zero =>
    have : IsEmpty |(skeletonOfMono (⊥ : K.Subcomplex).ι 0 : SSet.{u})| := ⟨fun z => by
      obtain ⟨n, ⟨x, hx⟩, t, -⟩ := exists_simplex z
      have h : x ∈ (skeletonOfMono (⊥ : K.Subcomplex).ι 0).obj (op ⦋n⦌) := hx
      rw [skeletonOfMono_zero] at h
      obtain ⟨⟨y, hy⟩, -⟩ := h
      simp at hy⟩
    exact ⟨inferInstance, inferInstance⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih
    have hP := (isPushout (⊥ : K.Subcomplex).ι d).map SSet.toTop
    have := compactSpace_of_finite (sigmaBoundary (⊥ : K.Subcomplex).ι d)
    have := compactSpace_of_finite (sigmaStdSimplex (⊥ : K.Subcomplex).ι d)
    have := t2Space_sigmaStdSimplex K d
    exact Attach.compact_t2_of_isPushout hP (injective_toTop_l K d)

/-- **Finite realizations are Hausdorff.** -/
theorem t2Space_of_finite : T2Space |K| := by
  obtain ⟨n, hn⟩ := K.hasDimensionLT_of_finite
  have htop : skeletonOfMono (⊥ : K.Subcomplex).ι n = ⊤ := by
    rw [eq_top_iff, Subcomplex.le_iff_contains_nonDegenerate]
    intro m x _
    exact (mem_skeletonOfMono_obj_iff_of_nonDegenerate _ x n).2
      (Or.inr (dim_lt_of_nonDegenerate (X := K) x n))
  let e := SSet.toTop.mapIso (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso K)
  have := (compact_t2_skeleton K n).2
  exact (TopCat.homeoOfIso e).symm.isEmbedding.t2Space

end Skeleton

end FiniteRealization

end StableAdams.GammaSpaceHomotopyTheory
