module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.RealizationReplacement
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Category.CGWH.Colimits
import StableAdams.Topology.Homotopy.SerreFibration.DirectedColimitClosedEmbedding
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sequential colimits of closed embeddings

Let `J` be a linear order isomorphic to `ℕ` (via `e : ℕ ≃o J`) and `G : J ⥤ TopCat` a diagram
whose successive maps are closed embeddings between T1 spaces. Then:

* all transition maps and all colimit inclusions are closed embeddings;
* every map from a compact space to the colimit factors through a stage (`exists_lift`);
* the colimit of weak Hausdorff spaces is weak Hausdorff (`isWeakHausdorff_of_isColimit`);
* `Hom(K, -)` commutes with the colimit for compact `K` (`isColimit_coyoneda`).

The same statements are then transported to `CGWH` (`CGWHSeq`).
-/

open CategoryTheory Limits Topology Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TopModel

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

section TopCat

variable {J : Type*} [LinearOrder J] (e : ℕ ≃o J) {G : J ⥤ TopCat.{u}}
  (hG : ∀ n : ℕ, IsClosedEmbedding (G.map (homOfLE (e.monotone n.le_succ))))
include hG

lemma isClosedEmbedding_map_e (b : ℕ) :
    ∀ {i : J} (h : i ≤ e b), IsClosedEmbedding (G.map (homOfLE h)) := by
  induction b with
  | zero =>
    intro i h
    obtain ⟨a, rfl⟩ := e.surjective i
    have : a = 0 := Nat.le_zero.1 (e.le_iff_le.1 h)
    subst this
    rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _, G.map_id]
    exact IsClosedEmbedding.id
  | succ b ih =>
    intro i h
    obtain ⟨a, rfl⟩ := e.surjective i
    by_cases hab : a ≤ b
    · rw [show homOfLE h = homOfLE (e.monotone hab) ≫ homOfLE (e.monotone b.le_succ) from
        Subsingleton.elim _ _, G.map_comp]
      exact (hG b).comp (ih _)
    · have : a = b + 1 := le_antisymm (e.le_iff_le.1 h) (by omega)
      subst this
      rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _, G.map_id]
      exact IsClosedEmbedding.id

lemma isClosedEmbedding_map {i j : J} (h : i ≤ j) : IsClosedEmbedding (G.map (homOfLE h)) := by
  obtain ⟨b, rfl⟩ := e.surjective j
  exact isClosedEmbedding_map_e e hG b h

lemma isClosedEmbedding_ι {c : Cocone G} (hc : IsColimit c) (j : J) :
    IsClosedEmbedding (c.ι.app j) :=
  PointedSimplicialSetModel.Tau.isClosedEmbedding_ι_of_isColimit (fun _ _ h => isClosedEmbedding_map e hG h) hc j

omit hG in
lemma range_ι_mono {c : Cocone G} {i j : J} (h : i ≤ j) :
    Set.range (c.ι.app i) ⊆ Set.range (c.ι.app j) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨G.map (homOfLE h) y, by rw [← ConcreteCategory.comp_apply, c.w]⟩

omit hG in
lemma exists_mem_range {c : Cocone G} (hc : IsColimit c) (x : c.pt) :
    ∃ n, x ∈ Set.range (c.ι.app (e n)) := by
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat.{u}) hc) x
  obtain ⟨n, rfl⟩ := e.surjective j
  exact ⟨n, y, hy⟩

/-- **Compact subsets of the colimit lie in a stage.** -/
theorem exists_range_subset (hT1 : ∀ j, T1Space (G.obj j)) {c : Cocone G} (hc : IsColimit c)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (g : C(K, c.pt)) :
    ∃ n, Set.range g ⊆ Set.range (c.ι.app (e n)) := by
  classical
  have hinj := fun j => (isClosedEmbedding_ι e hG hc j).injective
  by_contra hne
  have hne' : ∀ n, ∃ x ∈ Set.range g, x ∉ Set.range (c.ι.app (e n)) := fun n => by
    by_contra h'
    exact hne ⟨n, fun x hx => by
      by_contra hx'
      exact h' ⟨x, hx, hx'⟩⟩
  choose p hpg hp' using hne'
  have hcl : ∀ T ⊆ Set.range p, IsClosed T := by
    intro T hT
    refine (TopCat.isClosed_iff_of_isColimit _ hc T).2 fun j => ?_
    obtain ⟨N, rfl⟩ := e.surjective j
    have := hT1 (e N)
    refine Set.Finite.isClosed ?_
    have hsub : c.ι.app (e N) ⁻¹' T ⊆ ⋃ n ∈ Finset.range N, c.ι.app (e N) ⁻¹' {p n} := by
      intro y hy
      obtain ⟨n, hn⟩ := hT hy
      have hnN : n < N := by
        by_contra hnN
        exact hp' n (range_ι_mono (e.monotone (not_lt.1 hnN)) ⟨y, hn.symm⟩)
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨n, hnN, hn.symm⟩
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => ?_) hsub
    exact Set.Subsingleton.finite fun y hy y' hy' => hinj _ (hy.trans hy'.symm)
  have hSK : Set.range p ⊆ Set.range g := by rintro _ ⟨n, rfl⟩; exact hpg n
  have hScpt : IsCompact (Set.range p) :=
    (isCompact_range g.continuous).of_isClosed_subset (hcl _ le_rfl) hSK
  have : DiscreteTopology (Set.range p) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun s => ?_
    rw [← isClosed_compl_iff]
    have : ({s}ᶜ : Set (Set.range p)) = Subtype.val ⁻¹' (Set.range p \ {s.1}) := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_sdiff,
        Subtype.coe_prop, true_and]
      exact ⟨fun h h' => h (Subtype.ext h'), fun h h' => h (congrArg Subtype.val h')⟩
    rw [this]
    exact (hcl _ Set.sdiff_subset).preimage continuous_subtype_val
  have : CompactSpace (Set.range p) := isCompact_iff_compactSpace.1 hScpt
  have hSfin : (Set.range p).Finite := Set.finite_coe_iff.1 finite_of_compact_of_discrete
  choose m hm using fun x : c.pt => exists_mem_range e hc x
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ Set.range p, m x ≤ N :=
    ⟨hSfin.toFinset.sup m, fun x hx => Finset.le_sup (f := m) (hSfin.mem_toFinset.2 hx)⟩
  exact hp' N (range_ι_mono (e.monotone (hN _ ⟨N, rfl⟩)) (hm _))

/-- **Maps from compact spaces to the colimit factor through a stage.** -/
theorem exists_lift (hT1 : ∀ j, T1Space (G.obj j)) {c : Cocone G} (hc : IsColimit c)
    {K : Type u} [TopologicalSpace K] [CompactSpace K] (g : C(K, c.pt)) :
    ∃ n, ∃ g' : C(K, G.obj (e n)), (c.ι.app (e n)).hom.comp g' = g := by
  obtain ⟨n, hn⟩ := exists_range_subset e hG hT1 hc g
  have hemb := (isClosedEmbedding_ι e hG hc (e n)).isEmbedding
  let φ := hemb.toHomeomorph
  let g' : K → G.obj (e n) := fun k => φ.symm ⟨g k, hn ⟨k, rfl⟩⟩
  have hg' : ∀ k, c.ι.app (e n) (g' k) = g k := fun k =>
    congrArg Subtype.val (φ.apply_symm_apply ⟨g k, hn ⟨k, rfl⟩⟩)
  refine ⟨n, ⟨g', ?_⟩, ContinuousMap.ext hg'⟩
  rw [hemb.continuous_iff]
  have : (c.ι.app (e n) ∘ g') = g := funext hg'
  rw [this]
  exact g.continuous

/-- **Sequential colimits of closed embeddings of weak Hausdorff spaces are weak Hausdorff.** -/
theorem isWeakHausdorff_of_isColimit (hWH : ∀ j, IsWeakHausdorff (G.obj j)) {c : Cocone G}
    (hc : IsColimit c) : IsWeakHausdorff c.pt := by
  have hT1 : ∀ j, T1Space (G.obj j) := fun j => ⟨IsWeakHausdorff.isClosed_singleton (hWH j)⟩
  intro K g
  obtain ⟨n, g', hg'⟩ := exists_lift e hG hT1 hc g
  have : Set.range g = c.ι.app (e n) '' Set.range g' := by
    rw [← hg']; ext; simp
  rw [this]
  exact (isClosedEmbedding_ι e hG hc (e n)).isClosedMap _ (hWH (e n) K g')

/-- **`Hom(K, -)` commutes with sequential colimits of closed embeddings for compact `K`.** -/
noncomputable def isColimit_coyoneda (hT1 : ∀ j, T1Space (G.obj j)) {c : Cocone G}
    (hc : IsColimit c) (K : TopCat.{u}) [CompactSpace K] :
    IsColimit ((coyoneda.obj (op K)).mapCocone c) := by
  have : Nonempty J := ⟨e 0⟩
  refine Types.FilteredColimit.isColimitOf _ _ (fun g => ?_) (fun i j xi xj hij => ?_)
  · obtain ⟨n, g', hg'⟩ := exists_lift e hG hT1 hc g.hom
    refine ⟨e n, TopCat.ofHom g', TopCat.ext fun k => ?_⟩
    exact (ConcreteCategory.congr_hom (congrArg TopCat.ofHom hg') k).symm
  · refine ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
    change xi ≫ G.map _ = xj ≫ G.map _
    ext k
    apply (isClosedEmbedding_ι e hG hc (max i j)).injective
    have h1 := ConcreteCategory.congr_hom hij k
    change (xi ≫ c.ι.app i) k = (xj ≫ c.ι.app j) k at h1
    rw [← c.w (homOfLE (le_max_left i j)), ← c.w (homOfLE (le_max_right i j))] at h1
    simpa using h1

end TopCat

/-! ### Transport to CGWH -/

section CGWHSeq

variable {J : Type*} [LinearOrder J] [HasColimitsOfShape J TopCat.{u}] (e : ℕ ≃o J)
  {F : J ⥤ CGWH.{u}}
  (hF : ∀ n : ℕ, IsClosedEmbedding (cgwhToTop.map (F.map (homOfLE (e.monotone n.le_succ)))))
include hF

/-- The inclusion `CGWH ⥤ TopCat` preserves sequential colimits of closed embeddings. -/
lemma preservesColimit_seq : PreservesColimit F cgwhToTop := by
  have hWH := isWeakHausdorff_of_isColimit e (G := F ⋙ cgwhToTop) hF
    (fun j => (F.obj j).2) (colimit.isColimit _)
  exact preservesColimit_of_isColimit F (colimit.isColimit _) hWH

/-- **Compact objects of CGWH are small with respect to sequential colimits of closed
embeddings.** -/
lemma preservesColimit_coyoneda_seq (K : CGWH.{u}) [CompactSpace (cgwhToTop.obj K)] :
    PreservesColimit F (coyoneda.obj (op K)) := by
  have := preservesColimit_seq e hF
  have hT1 : ∀ j, T1Space ((F ⋙ cgwhToTop).obj j) :=
    fun j => ⟨IsWeakHausdorff.isClosed_singleton (F.obj j).2⟩
  have : PreservesColimit (F ⋙ cgwhToTop) (coyoneda.obj (op (cgwhToTop.obj K))) :=
    ⟨fun {c} hc => ⟨isColimit_coyoneda e (G := F ⋙ cgwhToTop) hF hT1 hc (cgwhToTop.obj K)⟩⟩
  -- `Hom_CGWH(K, -) ≅ Hom_TopCat(K, -) ∘ cgwhToTop`
  let φ : coyoneda.obj (op K) ≅ cgwhToTop ⋙ coyoneda.obj (op (cgwhToTop.obj K)) :=
    NatIso.ofComponents (fun X => (cgwhToTopFullyFaithful.homEquiv (X := K) (Y := X)).toIso)
      (fun f => by ext g; simp [Functor.FullyFaithful.homEquiv])
  exact preservesColimit_of_natIso F φ.symm

end CGWHSeq

end StableAdams.GammaSpaceHomotopyTheory.TopModel
